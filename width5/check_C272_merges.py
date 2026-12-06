"""Saturate the C272 grammar using the compiled quotient enumerator."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from subprocess import check_output

import networkx as nx


def proper_cut_bound(graph):
    """Add one exterior vertex and rule out nontrivial cuts of size at most three."""
    exterior = len(graph)
    edges = list(graph.edges)
    for v, degree in graph.degree:
        edges.extend([(v, exterior)] * (3 - degree))
    multiplicities = Counter(edges)
    adjacency = [0] * (exterior + 1)
    for u, v in multiplicities:
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
    # Any cut of size one or two extends to a triple and remains a cut.
    for cut in combinations(edges, 3):
        for u, v in cut:
            multiplicities[u, v] -= 1
            if not multiplicities[u, v]:
                adjacency[u] ^= 1 << v
                adjacency[v] ^= 1 << u
        reached = pending = 1 << exterior
        while pending:
            bit = pending & -pending
            pending ^= bit
            new = adjacency[bit.bit_length() - 1] & ~reached
            reached |= new
            pending |= new
        for u, v in cut:
            adjacency[u] |= 1 << v
            adjacency[v] |= 1 << u
            multiplicities[u, v] += 1
        # A single interior vertex may be isolated by a three-edge cut.
        if reached.bit_count() < exterior:
            return False
    return True


def canonical_candidates(order, output, leaf_children=(), palette=range(4)):
    by_colors = defaultdict(set)
    for row in output.splitlines():
        values = list(map(int, row.split()))
        colors, endpoints = values[:order], values[order:]
        vertices = sorted(range(order), key=colors.__getitem__)
        renumber = {vertex: i for i, vertex in enumerate(vertices)}
        graph = nx.empty_graph(order)
        graph.add_edges_from(
            (renumber[u], renumber[v]) for u, v in zip(endpoints[::2], endpoints[1::2])
        )
        by_colors[tuple(colors[v] for v in vertices)].add(
            nx.to_graph6_bytes(graph, header=False).rstrip()
        )

    for child_colors, child in leaf_children:
        for vertex, degree in child.degree:
            if degree == 3:
                continue
            graph = child.copy()
            graph.add_edge(vertex, order - 1)
            for leaf_color in palette:
                colors = child_colors + (leaf_color,)
                vertices = sorted(range(order), key=colors.__getitem__)
                renumber = {v: i for i, v in enumerate(vertices)}
                colored = nx.empty_graph(order)
                colored.add_edges_from((renumber[u], renumber[v]) for u, v in graph.edges)
                row = nx.to_graph6_bytes(colored, header=False).rstrip()
                by_colors[tuple(colors[v] for v in vertices)].add(row)

    for colors, rows in sorted(by_colors.items()):
        color_partition = "".join(chr(ord("a") + color) for color in colors)
        source = b"\n".join(sorted(rows)) + b"\n"
        canonical = check_output(["labelg", "-q", "-f" + color_partition], input=source)
        for row in sorted(set(canonical.splitlines())):
            graph = nx.from_graph6_bytes(row)
            if order > 2:
                deficits = [3 - degree for _, degree in graph.degree]
                assert sum(deficits) == 4 + order % 2
                assert all(0 <= d <= 1 + order % 2 for d in deficits)
            if order == 2 or proper_cut_bound(graph):
                yield colors, graph


def maximum_merge_order(width, largest_by_parity):
    maximum = 0
    for homes in range(width + 2):
        for singles in range(5):
            for fours in range(5):
                for fives in range(5 if width == 5 and largest_by_parity[1] else 1):
                    parity = (homes + singles + fives) % 2
                    if width == 4 and parity:
                        continue
                    incidence_sum = 4 + parity + 3 * singles + 4 * fours + 5 * fives
                    if incidence_sum <= 2 * (width + 1) + homes:
                        maximum = max(
                            maximum,
                            homes + singles + fours * largest_by_parity[0]
                            + fives * largest_by_parity[1],
                        )
    return maximum


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable")
    parser.add_argument("--max-order", type=int, default=62)
    parser.add_argument("--width", type=int, choices=(4, 5), default=4)
    parser.add_argument("--plain", action="store_true")
    parser.add_argument("--palette", default="0123")
    args = parser.parse_args()
    if not 2 <= args.max_order <= 62:
        parser.error("maximum order must be between 2 and 62")

    if not args.palette or any(color not in "0123" for color in args.palette):
        parser.error("palette must specify one or more colors from 0 through 3")
    palette = [0] if args.plain else sorted(set(map(int, args.palette)))
    palette_mask = sum(1 << color for color in palette)

    templates = [
        (colors, nx.path_graph(2))
        for colors in combinations_with_replacement(palette, 2)
    ]
    largest_by_parity = [2, 0]
    print(f"order 2: {len(templates)} survivors (single-edge base case)", flush=True)
    orders = range(4, args.max_order + 1, 2) if args.width == 4 else range(3, args.max_order + 1)
    for order in orders:
        records = (
            (len(graph), graph.number_of_edges(), *colors, *tuple(v for edge in graph.edges for v in edge))
            for colors, graph in templates
        )
        data = "".join(" ".join(map(str, record)) + "\n" for record in records).encode()
        command = [args.executable, str(order), str(args.width), str(palette_mask)]
        output = check_output(command, input=data)
        leaf_children = [
            (colors, graph) for colors, graph in templates if len(graph) == order - 1
        ] if order % 2 else []
        batch = list(canonical_candidates(order, output, leaf_children, palette))
        templates.extend(batch)
        if batch:
            largest_by_parity[order % 2] = order
        print(f"order {order}: {len(batch)} survivors ({len(output.splitlines())} raw)", flush=True)
        if args.width == 4 and palette_mask == 15 and order <= 8:
            assert len(batch) == {2: 10, 4: 3, 6: 11, 8: 7}[order]
        cutoff = (2 * largest_by_parity[0] + 6 if args.width == 4
                  else maximum_merge_order(args.width, largest_by_parity))
        if order >= cutoff:
            print(f"CLOSED at maximum surviving order {max(largest_by_parity)}", flush=True)
            return
    print(f"INCOMPLETE, largest even/odd orders {largest_by_parity}", flush=True)


if __name__ == "__main__":
    main()
