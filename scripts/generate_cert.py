import json
import pathlib

SCRATCH = pathlib.Path(r"C:\Users\lluis\.gemini\antigravity\brain\213144a0-ca09-438a-be25-23a465e6733d\scratch")
REPO = pathlib.Path(r"C:\Trabajo\erdos-170-autocorrelation")

cert = json.loads((SCRATCH / "cert_autocorr_nu2000.json").read_text(encoding="utf-8"))
nu = cert["nu"]          # 2000
Q = cert["Q"]            # 10^8
z0 = cert["z0"]          # 320
L_int = cert["L_int"]    # 62665000
B_int = cert["B_int"]    # length 2000
total_mass = cert["total_mass"]
assert len(B_int) == nu
assert all(B_int[i] == 0 for i in range(z0))
B_nz = B_int[z0:]
nz_len = len(B_nz)       # 1680

# Format list nicely (16 ints per line)
def fmt_list(xs, indent="  "):
    lines = []
    for i in range(0, len(xs), 16):
        chunk = ", ".join(str(x) for x in xs[i : i + 16])
        lines.append(indent + chunk)
    return "[\n" + ",\n".join(lines) + "\n]"

cert_data_lean = f"""/-!
# Exact Integer Autocorrelation Certificate for Erdős Problem #170 (`ν = {nu}`, `c² ≤ 2.437416 < 39/16`)

Pure unsigned `Nat` data and kernel-verified checkers (zero `native_decide`, zero `sorry`).
- `NU = {nu}`, `Q_DEN = {Q}`, `Z0 = {z0}` leading zero bins, `L_INT = {L_int}`.
- Total integer mass `∑ B + L_INT = {total_mass}`, giving
  `c² ≤ {total_mass}² / ({Q})² = {total_mass**2} / {Q**2} ≈ {total_mass**2 / Q**2:.12f} < 39 / 16 = 2.4375`.
-/

namespace AutocorrRulers.CertData

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def NU : Nat := {nu}
def Q_DEN : Nat := {Q}
def TARGET_SQ : Nat := {Q * Q}
def Z0 : Nat := {z0}
def L_INT : Nat := {L_int}
def TOTAL_MASS : Nat := {total_mass}

/-- Nonzero tail `B_int[320..1999]` of length `{nz_len}`. -/
def B_nz : List Nat := {fmt_list(B_nz)}

/-- Full `2000`-bin integer profile (`320` leading zeros followed by `B_nz`). -/
def B_all : List Nat := List.replicate Z0 0 ++ B_nz

/-- Fast pure-Nat tail-recursive dot product (~12,700 MAC/s in Lean 4 kernel WHNF). -/
def dotSimple : List Nat → List Nat → Nat → Nat
  | x :: xs, y :: ys, acc => dotSimple xs ys (Nat.add acc (Nat.mul x y))
  | _, _, acc => acc

/-- Correlation `corrAt k = ∑_{{t=0}}^{{1679-k}} B_nz[t] * B_nz[t+k] = ∑_{{a=0}}^{{1999-k}} B_all[a] * B_all[a+k]`. -/
def corrAt (k : Nat) : Nat :=
  dotSimple B_nz (B_nz.drop k) 0

/-- Check single bin `i` against precomputed `c0 = corrAt i` and `c1 = corrAt (i + 1)` and `bi = B_all.getD i 0`. -/
def checkBin (bi c0 c1 : Nat) : Bool :=
  let atom := Nat.mul L_INT bi
  let lhs0 := Nat.mul NU (Nat.add c0 atom)
  let lhs1 := Nat.mul NU (Nat.add c1 atom)
  match Nat.ble TARGET_SQ lhs0, Nat.ble TARGET_SQ lhs1 with
  | true, true => true
  | _, _ => false

/-- Check consecutive bins `lo, lo+1, ..., hi-1` computing each `corrAt k` ONCE!
Takes `bs = B_all.drop lo`, `rem0 = B_nz.drop lo`, `c0 = dotSimple B_nz rem0 0`, and `cnt = hi - lo`. -/
def checkWalk : List Nat → List Nat → Nat → Nat → Bool
  | _, _, _, 0 => true
  | bi :: bs, rem0, c0, Nat.succ n =>
    let rem1 := rem0.tail
    let c1 := dotSimple B_nz rem1 0
    match checkBin bi c0 c1 with
    | false => false
    | true => checkWalk bs rem1 c1 n
  | [], _, _, Nat.succ _ => false

/-- Top-level slice checker for `i ∈ [lo, hi)`. -/
def checkSlice (lo hi : Nat) : Bool :=
  let rem0 := B_nz.drop lo
  checkWalk (B_all.drop lo) rem0 (dotSimple B_nz rem0 0) (hi - lo)

/-- Check tail bins `i ∈ [1680, 2000)` where `corrAt i = corrAt (i + 1) = 0`. -/
def checkTail : List Nat → Bool
  | [] => true
  | bi :: bs =>
    match Nat.ble TARGET_SQ (Nat.mul NU (Nat.mul L_INT bi)) with
    | false => false
    | true => checkTail bs

def sumNat : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumNat xs (Nat.add acc x)

theorem B_nz_length : B_nz.length = {nz_len} := by decide
theorem B_all_length : B_all.length = {nu} := by decide
theorem sum_B_nz : sumNat B_nz 0 = {sum(B_nz)} := by decide
theorem tail_ok : checkTail (B_all.drop {nz_len}) = true := by decide

end AutocorrRulers.CertData
"""

(REPO / "AutocorrRulers" / "CertData.lean").write_text(cert_data_lean, encoding="utf-8", newline="\n")

# Partition [0, 1680) into 8 slices of EQUAL quadratic MAC work!
# Work for k is (1680 - k); total work = 1680 * 1681 / 2 = 1,412,040.
total_work = nz_len * (nz_len + 1) // 2
n_slices = 8
bounds = [0]
cur_work = 0
target_per_slice = total_work / n_slices
for k in range(nz_len):
    cur_work += (nz_len - k)
    if cur_work >= target_per_slice * len(bounds) and len(bounds) < n_slices:
        bounds.append(k + 1)
bounds.append(nz_len)
print("Balanced slice bounds:", bounds)

for s in range(n_slices):
    lo, hi = bounds[s], bounds[s + 1]
    work = sum(nz_len - k for k in range(lo, hi))
    slice_code = f"""import AutocorrRulers.CertData

namespace AutocorrRulers.Check

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Kernel-verified slice {s}: covers `i ∈ [{lo}, {hi})` ({hi - lo} bins, {work:,} MACs). -/
theorem slice_{s}_ok : AutocorrRulers.CertData.checkSlice {lo} {hi} = true := by decide

end AutocorrRulers.Check
"""
    (REPO / "AutocorrRulers" / "Check" / f"Slice{s}.lean").write_text(slice_code, encoding="utf-8", newline="\n")

# Write CheckAll.lean importing all 8 slices
imports = "\n".join(f"import AutocorrRulers.Check.Slice{s}" for s in range(n_slices))
check_all = f"""{imports}

namespace AutocorrRulers.Check

/-- All 8 kernel-verified slices covering `[0, {nz_len})` (plus `tail_ok` covering `[{nz_len}, {nu})`). -/
def sliceBounds : List (Nat × Nat) := {[tuple(bounds[i:i+2]) for i in range(n_slices)]}

end AutocorrRulers.Check
"""
(REPO / "AutocorrRulers" / "CheckAll.lean").write_text(check_all, encoding="utf-8", newline="\n")
print("Generated CertData.lean, Check/Slice0..7.lean, and CheckAll.lean!")
