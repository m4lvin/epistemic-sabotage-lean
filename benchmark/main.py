import os
import matplotlib.pyplot as plt
import subprocess
import sys
import json
import time

def draw_bargraph(example_names, benchmark_data, file_name="benchmark.png"):
    # This function depends on the matplotlib version 3.11 and above
    print(f"Creating the benchmark.png")
    benchmark_data = dict(filter(lambda x: x[0] in ['graph', 'history'], benchmark_data.items()))
    fig, ax = plt.subplots(figsize=(10, 6), layout='constrained')
    res = ax.grouped_bar(benchmark_data, tick_labels=example_names, group_spacing=1, colors=['r', 'b'])
    for container in res.bar_containers:
        ax.bar_label(container, padding=2)
    ax.set_ylabel('Execution Time(s)')
    ax.set_title('Benchmark for sabokcheck')
    ax.legend(loc='upper left', ncols=2)
    ax.set_ylim(0,1.1)
    # plt.show()

    plt.savefig(file_name, dpi=300, bbox_inches='tight')
    print(f"Done creating benchmark.png")

def save_data(benchmark_data, file_name="benchmark-data.json"):
    print(f"Writing the benchmark results to {file_name}")
    with open(file_name, "w") as f:
        json.dump(benchmark_data, f)
    print(f"Done writing to {file_name}")

def run_benchmark(exe_path, test_input, type):
    command = [exe_path, type, test_input]
    start_time = time.perf_counter()
    result = None
    try:
        result = subprocess.run(
        command,
        check=True,
        capture_output=True,
        text=True
        )

        end_time = time.perf_counter()

        # print(f"Time elapsed: {:.4f} seconds")
        # print(result.stdout) # Uncomment to see the output

    except subprocess.CalledProcessError as e:
        print(f"Command failed with return code {e.returncode}")
    except Exception as e:
        print(f"Error: {e}")

    return (result, end_time - start_time )

def main(exe_path='../.lake/build/bin/sabokcheck',
         test_path='../input-examples', time_data_accuracy=5):

    benchmark_data = {
        'graph' : [],
        'history' :[],
        'res-graph':[],
        'res-history':[]
    }
    exe_path = os.path.abspath(os.path.expanduser(exe_path))
    test_path = os.path.abspath(os.path.expanduser(test_path))

    if os.path.exists(exe_path):
        if os.path.exists(test_path):
            examples = os.listdir(test_path)
            for example in examples:
                print(f"Running benchmark on {example}")
                res_1, time_elapsed_1 = run_benchmark(exe_path, os.path.join(test_path,example),"--history")
                res_2, time_elapsed_2 = run_benchmark(exe_path, os.path.join(test_path,example), "--graph")

                benchmark_data['graph'].append(round(time_elapsed_2,time_data_accuracy))
                benchmark_data['res-graph'].append(res_2.stdout)

                benchmark_data['history'].append(round(time_elapsed_1, time_data_accuracy))
                benchmark_data['res-history'].append(res_1.stdout)

            return {"examples" : examples, "benchmark-data": benchmark_data}
        else:
            print(f"Invalid path for test items: {test_path}")
            print("Usage: python3 main.py path/to/the/executable  path/to/the/folder/containg/test/inputs/for/bench/marking")
    else:
        print(f"invalid path for executable: {exe_path}")
        print("Usage: python3 main.py path/to/the/executable  path/to/the/folder/containg/test/inputs/for/bench/marking")


if __name__ == "__main__":
    res = dict()
    if len(sys.argv) > 1:
        try:
            exe_path = sys.argv[1]
            test_path = sys.argv[2]
            res = main(exe_path, test_path)
        except Exception as e:
            print(f"Error:{e}")
            print("Usage: python3 main.py path/to/the/executable  path/to/the/folder/containg/test/inputs/for/bench/marking")
    else:
        res = main()


    if not os.path.isfile("benchmark-data.json"):
        save_data(res)
    else:
        print("Json file already exists")

    draw_bargraph(res['examples'], res['benchmark-data'])
