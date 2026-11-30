import Paper7.DenseMarginalTerminal

/-! An odd inverse is computed from its finite word alone, using three
integral instructions per public precision-doubling round. -/
noncomputable section
namespace Paper7.DenseMarginalFile.Newton
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open FinitePrecision (Word)
attribute [local irreducible] Computes Prints

def iter (v : ℤ) : ℕ → ℤ
  | 0 => 1
  | t+1 => let y := iter v t; y * (2 - v*y)

theorem error (v : ℤ) (j : ℕ) : 1-v*iter v j = (1-v)^(2^j) := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    rw [pow_succ (2:ℕ), pow_mul, ← ih, iter]
    ring

def rounds (r : ℕ) := Nat.clog 2 (r+1)

theorem inverse (r : ℕ) (v : ℤ) (odd : Odd v) : ((v * iter v (rounds r) : ℤ) : Word r) = 1 := by
  obtain ⟨t,ht⟩ := odd
  have enough : r ≤ 2 ^ rounds r := (Nat.le_succ r).trans (Nat.le_pow_clog (by decide) _)
  have divides : (2 : ℤ)^r ∣ 1 - v * iter v (rounds r) := by
    rw [error, show 1-v=2*(-t) by omega,mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ enough) _
  rw [← Int.cast_one (R := Word r)]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Int.modEq_iff_dvd] using divides

structure Job where
  r : ℕ
  bits : 0 < r
  v : ℤ

namespace Job
def file (x : Job) := pair (tally x.r) (pair (tally (rounds x.r))
  (pair (scalar x.r x.v) (pair (scalar x.r 2) (scalar x.r 1))))
def frame (x : Job) (j : ℕ) := pair x.file (pair (tally j) (scalar x.r (iter x.v j)))
abbrev At := SumDispatch.Item (fun x : Job => rounds x.r)
def current (z : At) := z.1.frame z.2.val

theorem step : Computes current (fun z => decide (z.2.val+1=rounds z.1.r)::z.1.frame (z.2.val+1)) := by
  have old := (copy current).computes
  let w := fun z : At => z.1.r
  let y := fun z : At => iter z.1.v z.2.val
  have vy := Words.arithmetic current w (fun z => z.1.v) y .mul old.first.second.second.first old.second.second
  have d := Words.arithmetic current w (fun _ => 2) _ .sub old.first.second.second.second.first vy
  have next := Words.arithmetic current w y _ .mul old.second.second d
  have idx := plus (show N current (fun z => z.2.val) from old.second.first) (const _ 1)
  exact (equals idx old.first.second.first).append (old.first.both (idx.both next))

theorem computed : Words.Out file r (fun x => iter x.v (rounds x.r)) := by
  have sz (x : Job) (j : ℕ) (live : j ≤ rounds x.r) : (x.frame j).length ≤ 10*(x.file.length+1)^1 := by
    simp only [frame,file,scalar,tally,NativeDfsLeaf.Product.pair_size,NativeBinary.encode_length,List.length_replicate,pow_one]
    omega
  have len (x : Job) : rounds x.r ≤ 1*(x.file.length+1)^1 := by
    simp only [file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,Nat.one_mul,pow_one]; omega
  have init : Prints file (fun x => x.frame 0) :=
    (copy file).both ((constant file []).both (copy file).second.second.second.second)
  exact Loops.bounded file _ (fun x => rounds x.r) frame (fun x => Nat.clog_pos (by decide) (by have := x.bits; omega))
    10 1 sz 1 1 len init (copy _).second.second step
end Job

end Paper7.DenseMarginalFile.Newton
#print axioms Paper7.DenseMarginalFile.Newton.inverse
#print axioms Paper7.DenseMarginalFile.Newton.Job.computed
