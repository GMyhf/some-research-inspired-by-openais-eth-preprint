import SharpFlowerRawBoot
import SharpFlowerRuntimeFuel
import CPThinSchedule
import Paper7.NativePublicNumberFiles

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators

theorem dyadic_index_numeric (L : ℕ) :
    ETHSharpOuter.dyadicIndex L=(Nat.clog 2 (L+1)+1)/2 := by
  have choice (j : ℕ) : ETHSharpOuter.dyadicIndex L≤j ↔ Nat.clog 2 (L+1)≤2*j := by
    unfold ETHSharpOuter.dyadicIndex ETHSharpOuter.quota
    rw [Nat.clog_le_iff_le_pow (by decide : 1<2),Nat.clog_le_iff_le_pow (by decide : 1<2)]
    have r : (2:ℕ)^(2*j)=((2:ℕ)^j)^2 := by rw [←pow_mul,Nat.mul_comm j 2]
    rw [r]
    constructor
    · intro h
      have q := Nat.sqrt_lt'.mp (show Nat.sqrt L<2^j by omega)
      omega
    · intro h
      have q := Nat.sqrt_lt'.mpr (show L<(2^j)^2 by omega)
      omega
  let B := Nat.clog 2 (L+1)
  have upper := (choice ((B+1)/2)).mpr (show B≤2*((B+1)/2) by omega)
  have lower := (choice (ETHSharpOuter.dyadicIndex L)).mp le_rfl
  change B≤2*ETHSharpOuter.dyadicIndex L at lower
  change ETHSharpOuter.dyadicIndex L=(B+1)/2
  omega

structure BareRaw where
  vars : ℕ
  rows : List (Finset (Fin (2*vars)))

namespace BareRaw

def input (x : BareRaw) : Word := pair (tally x.vars) (records x.rows)
def M (k : ℕ) (x : BareRaw) := ETHSharpOuter.sourceParameter k x.vars
def fuel (k : ℕ) (x : BareRaw) := Paper7.MainSparse.depthConstant k (x.M k)*x.vars
def boot (k : ℕ) (x : BareRaw) : RawBoot k := ⟨x.vars,x.M k,x.fuel k,x.rows⟩

private theorem term₁ (g : BareRaw→ℕ) (a : Prints input (fun x=>tally (g x))) (p : Term 1) :
    Prints input (fun x=>tally (p.eval (fun _=>g x))) :=
  Files.term input (by decide) (fun x (_ : Fin 1)=>g x) (fun _=>a) p

private theorem sourceLog : Prints input (fun x => tally (ETHSharpOuter.sourceScale x.vars)) := by
  have read : Prints input (fun x=>tally x.vars) := fst_ _ _
  have grow : Prints input (fun x=>tally (max 1 x.vars)) := by
    apply (term₁ _ read ((Term.var 0).plus ((Term.constant 1).minus (.var 0)))).congr
    intro x
    congr 1
    change x.vars+(1-x.vars)=max 1 x.vars
    omega
  apply (NativePublicNumbers.logarithm_from input (fun x=>max 1 x.vars) (fun x=>lt_of_lt_of_le (by decide : 0<1) (le_max_left 1 x.vars)) grow).congr
  intro x
  unfold ETHSharpOuter.sourceScale
  cases x.vars <;> simp

private theorem secondLog :
    Prints input (fun x => tally (Nat.clog 2 (ETHSharpOuter.sourceScale x.vars+1))) :=
  NativePublicNumbers.logarithm_from input _ (fun _=>Nat.succ_pos _)
    (term₁ _ sourceLog ((Term.var 0).plus (.constant 1)))

private theorem dyadic :
    Prints input (fun x=>tally (ETHSharpOuter.dyadicIndex (ETHSharpOuter.sourceScale x.vars))) := by
  have plus := term₁ _ secondLog ((Term.var 0).plus (.constant 1))
  apply (NativePublicNumbers.quotient_from input
    (fun x=>Nat.clog 2 (ETHSharpOuter.sourceScale x.vars+1)+1) (fun _=>2)
    (fun _=>by change 0 < (2:ℕ); decide) plus (constant input (tally 2))).congr
  intro x
  rw [dyadic_index_numeric]

set_option maxHeartbeats 1200000 in
private theorem M_printer (k : ℕ) : Prints input (fun x => tally (x.M k)) := by
  let t := fun x : BareRaw => ETHSharpOuter.dyadicIndex (ETHSharpOuter.sourceScale x.vars)
  let lg := fun x : BareRaw => Nat.clog 2 (t x+1)
  let e := fun x : BareRaw => t x+lg x+ETHSharpOuter.ThinSparse.safetyExponent k
  let v : BareRaw→Fin 2→ℕ := fun x=>![t x,lg x]
  have calcLg : Prints input (fun x=>tally (lg x)) :=
    NativePublicNumbers.logarithm_from input (fun x=>t x+1) (fun _=>Nat.succ_pos _)
      (term₁ t dyadic ((Term.var 0).plus (.constant 1)))
  have vals (j : Fin 2) : Prints input (fun x=>tally (v x j)) := by
    fin_cases j
    · exact dyadic
    · exact calcLg
  have expo : Prints input (fun x=>tally (e x)) :=
    Files.term input (by decide : 2≤252) v vals
      (((Term.var 0).plus (.var 1)).plus (.constant (ETHSharpOuter.ThinSparse.safetyExponent k)))
  let top (x : BareRaw) := 2^(ETHSharpOuter.ThinSparse.safetyExponent k+2)*(ETHSharpOuter.sourceScale x.vars+1)^2
  have bound : Prints input (fun x=>tally (top x)) := by
    apply term₁ _ sourceLog ((Term.constant (2^(ETHSharpOuter.ThinSparse.safetyExponent k+2))).times
      (positionPower ((Term.var 0).plus (.constant 1)) 2)) |>.congr
    intro x
    apply congrArg tally
    rw [Term.times_value,position_power_eval]
    rfl
  change Prints input (fun x=>tally (2^e x))
  exact NativePublicNumbers.power_from input e top (fun x=>ETHSharpOuter.source_parameter_bound k x.vars)
    expo bound

private def termPow {r : ℕ} (p : Term r) : ℕ→Term r
  | 0 => .constant 1
  | j+1 => (termPow p j).times p

private theorem termPow_eval {r : ℕ} (p : Term r) (j : ℕ) (v : Fin r→ℕ) :
    (termPow p j).eval v=(p.eval v)^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [termPow,Term.times_value,ih,pow_succ]
private def sumPowers (p : Term 2) (r : List ℕ) (s : Term 2) : Term 2 :=
  r.foldl (fun a i=>a.plus (termPow p i)) s

private theorem sumPowers_eval (p : Term 2) (xs : List ℕ) (s : Term 2) (v : Fin 2→ℕ) :
    (sumPowers p xs s).eval v = s.eval v+(xs.map (fun i=>(p.eval v)^i)).sum := by
  induction xs generalizing s with
  | nil => simp [sumPowers]
  | cons j xs ih =>
    change (sumPowers p xs (s.plus (termPow p j))).eval v = _
    rw [ih]
    change s.eval v+(termPow p j).eval v+(xs.map (fun i=>(p.eval v)^i)).sum =
      s.eval v+((p.eval v)^j+(xs.map (fun i=>(p.eval v)^i)).sum)
    rw [termPow_eval,Nat.add_assoc]

private theorem range_sum (f : ℕ→ℕ) (n : ℕ) :
    ((List.range n).map f).sum=∑ i∈Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem fuel_printer (k : ℕ) : Prints input (fun x=>tally (x.fuel k)) := by
  let v : BareRaw→Fin 2→ℕ := fun x=>![x.vars,x.M k]
  have vals (i : Fin 2) : Prints input (fun x=>tally (v x i)) := by
    fin_cases i
    · exact fst_ _ _
    · exact M_printer k
  let P : Term 2 := (Term.constant 3).times (.var 1)
  let S := sumPowers P (List.range (k-1)) (Term.constant 0)
  apply (Files.term input (by decide : 2≤252) v vals
    (((Term.constant 4).times S).times (.var 0))).congr
  intro x
  apply congrArg tally
  dsimp only [S]
  rw [Term.times_value,Term.times_value,sumPowers_eval,range_sum]
  simp [fuel,Paper7.MainSparse.depthConstant,P,Term.times_value,Term.eval,v]

/-- Exact M and fuel are physically constructed in polynomial overhead
from the declared variable count and static width bound. Neither value
is part of the bare literal-row file. -/
theorem actual_schedule (k : ℕ) : Prints input (fun x=>(x.boot k).input) := by
  have n : Prints input (fun x=>tally x.vars) := fst_ _ _
  have rows : Prints input (fun x=>records x.rows) := snd_ _ _
  exact (n.both (M_printer k)).both ((fuel_printer k).both rows)

/-- Same measured ordinary run from bare declared-size and literal rows,
through the physically produced sharp schedule, to stack-only state. -/
theorem actual_boot (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a : ℕ, ∃ T W : RawBoot k→ℕ,
      ∀ x : BareRaw, let P:=A*(x.input.length+1)^a
      ∃ t≤P+1+T (x.boot k),
        FileCall.Returns Z o (Fields.word x.input) (Fields.word (x.boot k).end_) t (max P (W (x.boot k))) := by
  obtain ⟨D,o,T,W,raw⟩ := RawBoot.actual k
  obtain ⟨Z,q,A,a,forward_⟩ := forward (actual_schedule k) D o
  refine ⟨Z,q,A,a,T,W,?_⟩
  intro x
  obtain ⟨t,ht,ret⟩ := raw (x.boot k)
  obtain ⟨v,hv,ans⟩ := forward_ x (Fields.word (x.boot k).end_) t _ ret
  exact ⟨v,by omega,ans⟩

def rootFrame (k : ℕ) (x : BareRaw) : RuntimeFrame x.vars k :=
  ⟨(x.boot k).fuel,(x.boot k).bitmap.vector,(x.boot k).bitmap.len⟩

theorem actual_root_wire (k : ℕ) (x : BareRaw) (T : ETHSharpOuter.SparseDfs.SparseTree (Fin x.vars)) :
    (x.boot k).end_ = RuntimeNode.file (x.boot k).header (x.vars+1) ([(x.rootFrame k,T)],0) := rfl

#print axioms actual_root_wire
#print axioms actual_boot
#print axioms dyadic_index_numeric
#print axioms actual_schedule
end BareRaw
end ETHSharpOuter.SparseDfs.Flower





