import CanonicalDegreeTotal
import CanonicalDegreeSplit
import Paper7.NativeDfsFileTerms

/-! Actual unary cutoff input production. Only the measured scale (the
ceil-square-root factor of the outer schedule) is received. All totals,
division, maximum with 1, and final multiplication are charged. -/
namespace SharpETH.Compact.CanonicalDegrees.Cutoff
open Paper7 NativeDfsControl.Files
open NativeDfsNetwork.Directory.Creation.Assemble
open CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open SharpUpper.Canonical (Rows source)
open SharpETH.Compact.ActualTrack

def ceilRatio (N n : Nat) := (N+n-1)/n

theorem ceilRatio_index {N n i : Nat} (hn : 0<n) :
    i<ceilRatio N n ↔ n*i<N := by
  unfold ceilRatio
  change i+1≤(N+n-1)/n ↔ n*i<N
  rw [Nat.le_div_iff_mul_le hn, Nat.mul_comm (i+1) n, Nat.mul_succ]
  omega

structure Ratio where
  N : Nat
  n : Nat
  hn : 0<n

def Ratio.src (a : Ratio) := pair (tally a.N) (tally a.n)
def Ratio.site (s : Ratio × Nat) := pair s.1.src (tally s.2)
def Ratio.test (a : Ratio) (i : Nat) := if a.n*i<a.N then [true] else []

theorem ratio_test : Prints Ratio.site (fun s=>s.1.test s.2) := by
  let src := Ratio.site
  let val : Ratio × Nat→Fin 2→Nat := fun s=>![s.1.n,s.2]
  let r := copy src
  have dims (i : Fin 2) : Prints src (fun s=>tally (val s i)) := by
    fin_cases i
    · exact r.first.second
    · exact r.second
  have prod : Prints src (fun s=>tally (s.1.n*s.2)) := by
    apply (term src (by decide:2≤252) val dims ((Term.var 0).times (Term.var 1))).congr
    intro s
    rw [Term.times_value]
    rfl
  let rem := (r.first.first.both prod).then_
    (difference (fun s : Ratio × Nat=>tally s.1.N) (fun s=>tally (s.1.n*s.2)))
  apply (rem.ifEmpty (constant src []) (constant src [true])).congr
  intro s
  by_cases h : s.1.n*s.2<s.1.N
  · simp [Ratio.test,h,tally,show s.1.N-s.1.n*s.2≠0 by omega]
  · simp [Ratio.test,h,tally,show s.1.N-s.1.n*s.2=0 by omega]

theorem ratio_computes : Computes Ratio.src (fun a=>tally (ceilRatio a.N a.n)) := by
  let step := gather Ratio.src Ratio.N Ratio.test ratio_test.computes
  let before : Prints Ratio.src (fun a => limitInput a.N a.src) :=
    (copy Ratio.src).first.both (copy Ratio.src)
  apply (before.computes.then_ step).congr
  intro a
  let Q := ceilRatio a.N a.n
  have hQ : Q≤a.N := by
    by_contra! bad
    have more := (ceilRatio_index a.hn).mp bad
    have low : a.N≤a.n*a.N := by
      simpa using Nat.mul_le_mul_right a.N (show 1≤a.n from a.hn)
    omega
  have accum (j : Nat) : gathered Ratio.test a j = tally (min Q j) := by
    induction j with
    | zero => simp [gathered,tally]
    | succ j ih =>
      rw [gathered,List.range_succ,List.flatMap_append,List.flatMap_singleton]
      change gathered Ratio.test a j ++ a.test j = _
      rw [ih]
      by_cases yes : j<Q
      · have hi := (ceilRatio_index a.hn).mp yes
        simp only [Ratio.test,if_pos hi,min_eq_right (Nat.le_of_lt yes),
          min_eq_right (Nat.succ_le_iff.mpr yes),tally,List.replicate_succ']
      · have lo : ¬a.n*j<a.N := fun h=>(yes ((ceilRatio_index a.hn).mpr h))
        simp [Ratio.test,lo,min_eq_left (Nat.le_of_not_gt yes),
          min_eq_left (Nat.le_succ_of_le (Nat.le_of_not_gt yes))]
  simpa only [min_eq_left (Nat.le_succ_of_le hQ)] using accum (a.N+1)

structure JobInput where
  n : Nat
  rows : Rows
  b : Nat
  hn : 0<n

def JobInput.src (a : JobInput) := pair (tally a.b) (source a.n a.rows)
def JobInput.cutoff (a : JobInput) := max 1 (ceilRatio (total (a.n,a.rows)) a.n)*a.b
def JobInput.split (a : JobInput) : Split := ⟨a.n,a.rows,a.cutoff⟩

theorem computes_cutoff : Computes JobInput.src (fun a=>tally a.cutoff) := by
  let src := JobInput.src
  let raw := copy src
  have num := raw.second.computes.then_ (total_executes.reindex (fun a : JobInput=>(a.n,a.rows)))
  have den := raw.second.then_ (SharpUpper.Canonical.prints_declared_count.reindex
    (fun a : JobInput=>(a.n,a.rows)))
  let ratio := fun a : JobInput => Ratio.mk (total (a.n,a.rows)) a.n a.hn
  have quot := (num.both den.computes).then_ (ratio_computes.reindex ratio)
  have cap : Computes src (fun a=>tally (max 1 (ceilRatio (total (a.n,a.rows)) a.n))) := by
    let result := fun a : JobInput=>tally (ceilRatio (total (a.n,a.rows)) a.n)
    have z : Computes src result := quot
    apply (SharpUpper.Canonical.Loop.Computes.selectEmpty z (constant src [true]).computes z).congr
    intro a
    change (if (tally (ceilRatio (total (a.n,a.rows)) a.n)).length=0 then [true] else
      tally (ceilRatio (total (a.n,a.rows)) a.n)) = _
    cases h : ceilRatio (total (a.n,a.rows)) a.n with
    | zero => simp [tally]
    | succ j => simp [tally]
  let val : JobInput→Fin 2→Nat := fun a=>![max 1 (ceilRatio (total (a.n,a.rows)) a.n),a.b]
  let frame := fun a : JobInput => pair (tally (val a 0)) (tally (val a 1))
  have dims (i : Fin 2) : Prints frame (fun a=>tally (val a i)) := by
    fin_cases i
    · exact fst_ _ _
    · exact snd_ _ _
  let mul := term frame (by decide:2≤252) val dims ((Term.var 0).times (Term.var 1))
  apply ((cap.both raw.first.computes).then_ mul.computes).congr
  intro a
  change tally (((Term.var 0).times (Term.var 1)).eval (val a)) = _
  rw [Term.times_value]
  rfl

theorem computes_high : Computes JobInput.src (fun a=>a.split.high) :=
  (computes_cutoff.both (copy JobInput.src).second.computes).then_ (high_executes.reindex JobInput.split)

/-- Exact integer form of the high-incidence bound #marked ≤ n/b
when b is a positive scheduler scale. -/
theorem high_scaled (a : JobInput) : a.b*(a.split.high.countP id)≤a.n := by
  let N := total (a.n,a.rows)
  let R := ceilRatio N a.n
  let r := max 1 R
  let H := a.split.high.countP id
  have cover : N≤a.n*R := Nat.le_of_not_gt
    (fun h=>Nat.lt_irrefl R ((ceilRatio_index a.hn).mpr h))
  have rr : N≤r*a.n := by
    rw [Nat.mul_comm r a.n]
    exact cover.trans (Nat.mul_le_mul_left _ (le_max_right ..))
  have budget : (r*a.b+1)*H≤N := high_budget a.split
  have charge : r*(a.b*H)≤N := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right H (Nat.le_succ _)).trans budget
  exact Nat.le_of_mul_le_mul_left (charge.trans rr) ((Nat.succ_pos 0).trans_le (le_max_left ..))

#print axioms high_scaled
#print axioms ceilRatio_index
#print axioms computes_cutoff
#print axioms computes_high
end SharpETH.Compact.CanonicalDegrees.Cutoff


