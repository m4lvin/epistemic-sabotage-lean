# How to do the benchmark?
[Python 3](https://www.python.org/downloads/release/python-3146/) is used to create two scripts, [make_examples.py](./make_examples.py) and [benchmark.py](./benchmark.py), which handles benchmarking.
1. `python3 make_examples.py` is the one which creates examples of four types. Located in :
    - [../input-examples/bench-ex-1](../input-examples/bench-ex-1) 
    - [../input-examples/bench-ex-2](../input-examples/bench-ex-2)
    - [../input-examples/grid](../input-examples/grid)
    - [../input-examples/line-trans-cl](../input-examples/line-trans-cl)

2. `python3 benchmark.py` will do the benchmark and puts the results in [./json_data](json_data/). Same script plots the data using [Matplotlib](https://matplotlib.org/stable/index.html) and collects them in [./plots_png](plots_png/).

