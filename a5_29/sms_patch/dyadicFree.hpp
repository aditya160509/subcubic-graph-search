#ifndef DYADIC_FREE_H
#define DYADIC_FREE_H

#include "../sms.hpp"
#include "../graphChecker.hpp"
#include <vector>

class DyadicFreeChecker : public PartiallyDefinedGraphChecker
{
public:
    std::vector<int> lens;
    std::vector<std::vector<int>> adj;
    std::vector<int> path;
    std::vector<char> used;
    int start;
    int target;
    int mode;
    int hitEnd;
    int maxLen;
    const adjacency_matrix_t *mp;

    DyadicFreeChecker(int frequency, int maxL) : PartiallyDefinedGraphChecker(frequency)
    {
        maxLen = maxL;
        this->name = "DyadicFreeChecker";
    }

    bool dfs(int v, int depth)
    {
        if (depth == target)
        {
            if (mode == 0)
            {
                if ((*mp)[v][start] == truth_value_true)
                    return true;
                return false;
            }
            if ((*mp)[v][start] == truth_value_unknown)
            {
                hitEnd = v;
                return true;
            }
            return false;
        }
        for (size_t k = 0; k < adj[v].size(); k++)
        {
            int w = adj[v][k];
            if (w <= start || used[w])
                continue;
            used[w] = 1;
            path.push_back(w);
            if (dfs(w, depth + 1))
                return true;
            path.pop_back();
            used[w] = 0;
        }
        return false;
    }

    void checkProperty(const adjacency_matrix_t &matrix)
    {
        int n = matrix.size();
        mp = &matrix;
        adj.assign(n, std::vector<int>());
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (matrix[i][j] == truth_value_true)
                {
                    adj[i].push_back(j);
                    adj[j].push_back(i);
                }
        for (mode = 0; mode < 2; mode++)
        {
            for (int len = 4; len <= n && len <= maxLen; len = len * 2)
            {
                target = len;
                for (int s = 0; s < n; s++)
                {
                    start = s;
                    used.assign(n, 0);
                    used[s] = 1;
                    path.clear();
                    path.push_back(s);
                    if (dfs(s, 1))
                    {
                        forbidden_graph_t f;
                        for (int k = 0; k < len; k++)
                        {
                            int a = path[k];
                            int b = path[(k + 1) % len];
                            f.push_back({truth_value_true, {a, b}});
                        }
                        throw f;
                    }
                }
            }
        }
    }
};

#endif
