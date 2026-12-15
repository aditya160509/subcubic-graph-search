import sys
import shutil

if not __debug__:
    raise SystemExit("Enable assertions")

root = sys.argv[1]
here = sys.argv[2]
shutil.copy(here + "/dyadicFree.hpp", root + "/src/graphPropagators/dyadicFree.hpp")
p = root + "/src/options.hpp"
s = open(p).read()
old = "    bool samplePropagator = false;"
assert old in s
s = s.replace(old, old + "\n    bool dyadicFree = false;\n    int dyadicFreq = 1;\n    int dyadicMax = 1 << 20;", 1)
open(p, "w").write(s)
p = root + "/src/options.cpp"
s = open(p).read()
old = '      ("sample-propagator",  po::bool_switch(&propagatorsConfig.samplePropagator), "Example of a simple propagator")'
assert old in s
new = old + '\n      ("dyadic-free",  po::bool_switch(&propagatorsConfig.dyadicFree), "Forbid cycles of length 4, 8, 16, 32, ...")'
new = new + '\n      ("dyadic-freq",  po::value<int>(&propagatorsConfig.dyadicFreq), "Frequency of the dyadic cycle check")'
new = new + '\n      ("dyadic-max",  po::value<int>(&propagatorsConfig.dyadicMax), "Only forbid power cycle lengths up to this value")'
s = s.replace(old, new, 1)
old = '#include "graphPropagators/samplePropagator.hpp"'
assert old in s
s = s.replace(old, old + '\n#include "graphPropagators/dyadicFree.hpp"', 1)
old = """    if (propagatorsConfig.samplePropagator)
        solver->addPartiallyDefinedGraphChecker(new SamplePropagator());"""
assert old in s
s = s.replace(old, old + """

    if (propagatorsConfig.dyadicFree)
        solver->addPartiallyDefinedGraphChecker(new DyadicFreeChecker(propagatorsConfig.dyadicFreq, propagatorsConfig.dyadicMax));""", 1)
open(p, "w").write(s)
print("patched", root)
