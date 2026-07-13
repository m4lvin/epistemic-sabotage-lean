import os
import subprocess
import json
import time
import matplotlib.pyplot as plt

class Benchmark:
    def __init__(self, exe_path, test_path = '../input-examples/', time_acc = 5) -> None:
        self.exe_path = exe_path
        self.example_path = test_path
        self.timee_acc = time_acc

    def save_data(self, benchmark_data, file_name="benchmark-data.json"):
        print(f"Writing the benchmark results to {file_name}")
        with open(file_name, "w") as f:
            json.dump(benchmark_data, f)
        print(f"Done writing to {file_name}")

    def run_benchmark(self, test_input, type):
        command = [self.exe_path, type, test_input]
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

    def round_l(self, val, acc):
        if type(val) is float:
            return round(val,acc)
        else:
            return None

    def stdout_l(self, res):
        if res is not None:
            return res.stdout
        else:
            return None

    def benchmark(self):

        benchmark_data = {
            'graph' : [],
            'history' :[],
            'res-graph':[],
            'res-history':[]
        }
        test_path_c = self.example_path
        exe_path = full_path(self.exe_path)
        test_path = full_path(self.example_path)
        if os.path.exists(exe_path):
            if os.path.exists(test_path):
                examples = sorted(os.listdir(test_path), key = lambda x: int(x[3:].split('.')[0]))
                for example in examples:
                    print(f"Running benchmark on {os.path.join(test_path_c,example)} ...")
                    print("History Based :")
                    res_1, time_elapsed_1 = self.run_benchmark(os.path.join(test_path,example),"--history")
                    print("Graph Based :")
                    res_2, time_elapsed_2 = self.run_benchmark(os.path.join(test_path,example), "--graph")

                    benchmark_data['graph'].append(self.round_l(time_elapsed_2,self.timee_acc))
                    benchmark_data['res-graph'].append(self.stdout_l(res_2)) # type: ignore

                    benchmark_data['history'].append(self.round_l(time_elapsed_1, self.timee_acc))
                    benchmark_data['res-history'].append(self.stdout_l(res_1)) # type: ignore

                return {"examples" : [os.path.join(test_path_c,example) for example in examples], "benchmark-data": benchmark_data}
            else:
                raise Exception(f"Invalid path for test items: {test_path}")

        else:
            raise Exception(f"invalid path for executable: {exe_path}")


class MakePlot:
  def __init__(self,json_data:dict, file_name:str, plt_title:tuple[str,str]) -> None:
    self.g_data = json_data['benchmark-data']['graph']
    self.h_data = json_data['benchmark-data']['history']
    self.x_axis = [int(q.split('/')[-1].split('.')[0][3:]) for q in json_data['examples']]
    self.file_name = file_name
    self.plt_title = plt_title


  def build_plot_element(self, title:str):
    plt.plot(self.x_axis, self.g_data,color = 'red', linestyle='dashed', label="G Model Checking")
    plt.plot(self.x_axis, self.h_data, color = 'blue', linestyle='-.', label = "H Model Checking")
    plt.legend()
    plt.grid(True, linestyle=':', alpha=0.3)
    plt.xlabel('Formula depth(n)')
    plt.ylabel('Execution time')
    plt.title(title)

  def make_plot(self, switch:bool):
    # switch = True implies image will be saved, otherwise image will be drawn on the screen
    plt.rcParams.update({
      "text.usetex": True,
      "text.latex.preamble": r"\usepackage{amssymb}"  # Required for \lozenge and \blacksquare
      })
    plt.clf()
    self.build_plot_element(self.plt_title[0])
    try:
      # Force Matplotlib to draw the plot right now.
      # This will trigger the LaTeX compiler and catch any syntax errors.
      plt.gcf().canvas.draw()
    except Exception as e:
      print(f"There has been an error: {e}")
      print("Reverting to plain text...")
      # Disable usetex for the fallback.
      plt.clf()
      plt.rcParams.update({"text.usetex": False})
      self.build_plot_element(self.plt_title[1])


    if switch :
      plt.savefig(self.file_name, dpi=400, bbox_inches='tight'); print(f"Done creating {self.file_name}.")
    else:
      plt.show()

def make_plot(json_path, plt_title:tuple[str, str], plt_show_or_savefig:bool):
  data = {}
  with open(json_path, 'r') as f:
    data = json.load(f)

  pltr = MakePlot(data,f"plots_png/{json_path.split('/')[-1]}.png", plt_title)
  pltr.make_plot(plt_show_or_savefig)



full_path = lambda x: os.path.expanduser(os.path.abspath(x))

def main():
    N = 2
    examples = '../input-examples/'
    example_paths =list(filter(lambda x: os.path.isdir(x),map(lambda x : full_path(f'{examples}{x}'),os.listdir(examples))))
    json_output_path = 'json_data/'
    # list(map(lambda x: os.path.expanduser(os.path.abspath(x)),[f"../input-examples/bench-ex-{i+1}" for i in range(N)]+['../input-examples/grid/', '../input-examples/line-trans-cl/']))
    exe_path = '../.lake/build/bin/sabokcheck'

    ans = input("In case you already have the json data, Do you want to skip the benchmark and directly go to plotting the data ?(y/n)")
    ans = ans.lower()
    if not ans == 'y':
        print("Benmarking in the following folders:")
        for i in example_paths:
            print(i)

        for i in example_paths:
            ans = input(f'Do you want to run benchmark on :{i}?(Y/n)')
            ans = ans.lower()
            if ans == 'y':
                b_ob = Benchmark(exe_path, i)
                data = b_ob.benchmark()
                b_ob.save_data(data, f'{json_output_path}{i.split('/')[-1]}')
            else:
                print(f'Skipping {i}')

        print("Bench Marking done.")

    plot_titles= {"bench-ex-1":(r"$K \blacksquare \lozenge^n \lozenge \top \rightarrow \blacksquare K \lozenge^n \lozenge \top$", "K [D]<>^n <>T -> [D]K<>^n<>T"),
                  "line-trans-cl":(r"$\lozenge\blacklozenge^{\frac{n}{3}}\lozenge^{\frac{2n}{3}} K t$", "<><D>^(n/3)<>^(2n/3)K t"),
                "bench-ex-2":(r"$K\blacklozenge\lozenge^n \lozenge\top \land \blacksquare\neg K\lozenge^n \lozenge\top$", "K<D><>^n<>T & [D]~K <>^n<>T"),
                "grid":(r'$\lozenge\blacklozenge^{2}\lozenge^{n-1} K t$', "<><D>^(2)<>^(n-1)K t")
                }
                # (r"$\blacklozenge(K \lozenge \blacklozenge^n \square \bot \rightarrow \lozenge K \blacklozenge^n \square \bot)$","<D>(K<>(<D>)^n[]F -> <>K(<D>)^n[]F)"),
                # (r"$\blacklozenge\blacklozenge\lozenge^n K \blacklozenge\square\bot$", "<D><D>(<>)^n K<D>[]F")
                # ]

    ans = input("Do you want to start the plotting?(y/n)")
    ans = ans.lower()
    if ans =='y':
        lst_json_output_path = os.listdir(json_output_path)
        json_datas = list(map(lambda x : full_path(f'{json_output_path}{x}'), lst_json_output_path))
        for i in range(len(json_datas)):
            ans = input(f"Do you want to plot {json_datas[i]}?(Y/n)"); ans = ans.lower()
            if ans == 'y':
                make_plot(json_datas[i], plot_titles[lst_json_output_path[i]], True)
            else:
                print(f"Skipping plot for {i}")
    else:
        print("Skipping ploting.")



if __name__ == "__main__":
    main()
