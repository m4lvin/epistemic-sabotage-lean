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
    elapsed_time = None
    try:
        result = subprocess.run(
        command,
        check=True,
        capture_output=True,
        text=True
        )

        end_time = time.perf_counter()
        elapsed_time = end_time - start_time
        print(f"Execution time for {command[2].split("/")[-1]}: {time.strftime("%H:%M:%S", time.gmtime(elapsed_time))}")
        # print(result.stdout) # Uncomment to see the output

    except subprocess.CalledProcessError as e:
        print(f"Command failed with return code {e.returncode}")
    except Exception as e:
        print(f"Error: {e}")

    return (result, elapsed_time )

def round_l(val, acc):
    if type(val) is float:
        return round(val,acc)
    else:
        return None

def stdout_l(res):
    if res is not None:
        return res.stdout
    else:
        return None

def main(exe_path='../.lake/build/bin/sabokcheck',
         test_path='../input-examples', time_data_accuracy=5):

    benchmark_data = {
        'graph' : [],
        'history' :[],
        'res-graph':[],
        'res-history':[]
    }
    test_path_c = test_path
    exe_path = os.path.abspath(os.path.expanduser(exe_path))
    test_path = os.path.abspath(os.path.expanduser(test_path))
    if os.path.exists(exe_path):
        if os.path.exists(test_path):
            examples = sorted(os.listdir(test_path), key = lambda x: int(x[3:].split('.')[0]))
            for example in examples:
                print(f"Running benchmark on {os.path.join(test_path_c,example)} ...")
                print("History Based :")
                res_1, time_elapsed_1 = run_benchmark(exe_path, os.path.join(test_path,example),"--history")
                print("Graph Based :")
                res_2, time_elapsed_2 = run_benchmark(exe_path, os.path.join(test_path,example), "--graph")

                benchmark_data['graph'].append(round_l(time_elapsed_2,time_data_accuracy))
                benchmark_data['res-graph'].append(stdout_l(res_2)) # type: ignore

                benchmark_data['history'].append(round_l(time_elapsed_1, time_data_accuracy))
                benchmark_data['res-history'].append(stdout_l(res_1)) # type: ignore

            return {"examples" : [os.path.join(test_path_c,example) for example in examples], "benchmark-data": benchmark_data}
        else:
            print(f"Invalid path for test items: {test_path}")
            print("Usage: python3 main.py path/to/the/executable  path/to/the/folder/containg/test/inputs/for/bench/marking")
    else:
        print(f"invalid path for executable: {exe_path}")
        print("Usage: python3 main.py path/to/the/executable  path/to/the/folder/containg/test/inputs/for/bench/marking")


if __name__ == "__main__":
    res = dict()

    for i in [3]:

        # os.remove(f"benchmark-data-bench-ex-{i+1}.json") # use this to remove .json files

        if not os.path.isfile(f"benchmark-data-bench-ex-{i+1}.json"):
            res = main(test_path=f"../input-examples/bench-ex-{i+1}")
            save_data(res, f"benchmark-data-bench-ex-{i+1}.json")
        else:
            print("Json file already exists")
