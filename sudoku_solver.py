
import copy
import sys
import time
from collections import deque



def read_board(filename):
    board = []
    with open(filename, 'r') as f:
        for line in f:
            line = line.strip()
            if line:
                row = [int(ch) for ch in line]
                board.append(row)
    return board


def print_board(board):
    print("+-------+-------+-------+")
    for i, row in enumerate(board):
        if i > 0 and i % 3 == 0:
            print("+-------+-------+-------+")
        row_str = "| "
        for j, val in enumerate(row):
            if j > 0 and j % 3 == 0:
                row_str += "| "
            row_str += (str(val) if val != 0 else ".") + " "
        row_str += "|"
        print(row_str)
    print("+-------+-------+-------+")


def get_peers(row, col):
    peers = set()

    for c in range(9):
        if c != col:
            peers.add((row, c))

    for r in range(9):
        if r != row:
            peers.add((r, col))

    box_row, box_col = 3 * (row // 3), 3 * (col // 3)
    for r in range(box_row, box_row + 3):
        for c in range(box_col, box_col + 3):
            if (r, c) != (row, col):
                peers.add((r, c))

    return peers


PEERS = {(r, c): get_peers(r, c) for r in range(9) for c in range(9)}


def build_domains(board):
    domains = {}
    for r in range(9):
        for c in range(9):
            if board[r][c] != 0:
                domains[(r, c)] = {board[r][c]}
            else:
                used = set()
                # Collect values from the same row, column, box
                for peer in PEERS[(r, c)]:
                    if board[peer[0]][peer[1]] != 0:
                        used.add(board[peer[0]][peer[1]])
                domains[(r, c)] = set(range(1, 10)) - used
    return domains



def ac3(domains):
    queue = deque()
    for cell in domains:
        for peer in PEERS[cell]:
            queue.append((cell, peer))

    while queue:
        (xi, xj) = queue.popleft()
        if revise(domains, xi, xj):
            # If Xi's domain became empty, CSP is unsolvable
            if len(domains[xi]) == 0:
                return False
            # Add all arcs (Xk, Xi) where Xk is a peer of Xi (except Xj)
            for xk in PEERS[xi]:
                if xk != xj:
                    queue.append((xk, xi))
    return True


def revise(domains, xi, xj):
    revised = False
    # For the all-different constraint: value v in xi is inconsistent
    # only if xj's domain is exactly {v} (xj is forced to be v)
    for v in set(domains[xi]):
        # No value in xj's domain satisfies xi=v, xj!=v
        if domains[xj] == {v}:
            domains[xi].discard(v)
            revised = True
    return revised


def forward_check(domains, cell, value):
    pruned = []
    for peer in PEERS[cell]:
        if value in domains[peer]:
            domains[peer].discard(value)
            pruned.append((peer, value))
            if len(domains[peer]) == 0:
                return False, pruned
    return True, pruned


def restore_domains(domains, pruned):
    for (cell, value) in pruned:
        domains[cell].add(value)



def select_unassigned_variable(assignment, domains):
    unassigned = [cell for cell in domains if cell not in assignment]
    # Pick the cell with the smallest domain size
    return min(unassigned, key=lambda cell: len(domains[cell]))


def backtrack(assignment, domains, stats):
    stats['calls'] += 1

    # Base case: all 81 cells assigned => solution found
    if len(assignment) == 81:
        return assignment

    # Select the next variable to assign using MRV
    cell = select_unassigned_variable(assignment, domains)

    # Try each value in the cell's domain (sorted for determinism)
    for value in sorted(domains[cell]):
        # Check if this value is consistent with current assignment
        # (It should be, since we use forward checking, but we verify peers)
        if is_consistent(cell, value, assignment):

            # Assign the value
            assignment[cell] = value

            # Forward checking: propagate constraints to peers
            ok, pruned = forward_check(domains, cell, value)

            if ok:
                # Recurse
                result = backtrack(assignment, domains, stats)
                if result is not None:
                    return result

            # Failure: undo assignment and restore pruned values
            del assignment[cell]
            restore_domains(domains, pruned)

    # No value worked => backtrack
    stats['failures'] += 1
    return None


def is_consistent(cell, value, assignment):
    """
    Check if assigning 'value' to 'cell' is consistent with existing assignments.
    Ensures no peer already has the same value.
    """
    for peer in PEERS[cell]:
        if assignment.get(peer) == value:
            return False
    return True


def solve(filename):
    print(f"\n{'='*55}")
    print(f"  Solving: {filename}")
    print(f"{'='*55}")

    # Step 1: Read board
    board = read_board(filename)
    print("\nInitial Board:")
    print_board(board)

    # Step 2: Build domains
    domains = build_domains(board)

    # Step 3: AC-3 initial propagation
    if not ac3(domains):
        print("AC-3 detected no solution exists.")
        return None

    # Build initial assignment from cells with domain size 1
    # (includes pre-filled cells AND any cells solved by AC-3 alone)
    assignment = {}
    for cell, domain in domains.items():
        if len(domain) == 1:
            assignment[cell] = next(iter(domain))

    # Step 4: Backtracking search
    stats = {'calls': 0, 'failures': 0}
    start = time.time()
    result = backtrack(assignment, domains, stats)
    elapsed = time.time() - start

    # Step 5: Output results
    if result is None:
        print("No solution found.")
    else:
        # Reconstruct the solved board
        solved_board = [[0]*9 for _ in range(9)]
        for (r, c), val in result.items():
            solved_board[r][c] = val
        print("\nSolved Board:")
        print_board(solved_board)

    print(f"\n--- Statistics for {filename} ---")
    print(f"  BACKTRACK calls   : {stats['calls']}")
    print(f"  BACKTRACK failures: {stats['failures']}")
    print(f"  Time elapsed      : {elapsed:.4f} seconds")

    # Brief commentary on the numbers
    if stats['failures'] == 0:
        print("  Comment: Solved without any backtrack failures — AC-3 + forward")
        print("           checking constrained the search so effectively that no")
        print("           wrong assignment was ever made.")
    elif stats['failures'] < 10:
        print(f"  Comment: Very few failures ({stats['failures']}), indicating AC-3 and")
        print("           forward checking pruned the search space heavily.")
    elif stats['failures'] < 100:
        print(f"  Comment: Moderate failures ({stats['failures']}), meaning the puzzle")
        print("           required some real search beyond constraint propagation.")
    else:
        print(f"  Comment: High failures ({stats['failures']}), reflecting a very hard")
        print("           puzzle where extensive backtracking was needed despite")
        print("           AC-3 and forward checking.")

    return result


if __name__ == "__main__":
    puzzle_files = ["easy.txt", "medium.txt", "hard.txt", "veryhard.txt"]

    if len(sys.argv) > 1:
        puzzle_files = sys.argv[1:]

    for fname in puzzle_files:
        try:
            solve(fname)
        except FileNotFoundError:
            print(f"\n[ERROR] File not found: {fname}")
        except Exception as e:
            print(f"\n[ERROR] Could not solve {fname}: {e}")

    print(f"\n{'='*55}")
    print("  All puzzles processed.")
    print(f"{'='*55}\n")
