import time
import subprocess
import os
def print_time_elapsed():
  pass

def main(exe_path,type, test_path):
  command = [exe_path, type, test_path]



if __name__ == "__main__":
  exe_path = "../.lake/build/bin/sabokcheck"
  test_path = "../input-examples/bench-ex-4"
  main(os.path.abspath(os.path.expanduser(exe_path)), "--graph", os.path.abspath(os.path.expanduser(test_path)))
