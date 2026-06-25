import os
import matplotlib.pyplot as plt
import subprocess
import json
import time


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

    for i in range(4):
        main(test_path=f"../input-examples/bench-ex-{i+1}")

        if not os.path.isfile(f"benchmark-data-bench-ex-{i+1}.json"):
            save_data(res, f"benchmark-data-bench-ex-{i+1}.json")
        else:
            print("Json file already exists")
