import Paper7.QuadraticVerifierPhysicalPolicyGrid
import Paper7.WordMultiTapeFamilyWindow

namespace Paper7.CircuitBlocks.PackedReplay
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

theorem one {α:Type} (f:ℕ→List α) (s:ℕ):∀n,s<n→(∀i<n,i≠s→f i=[])→(List.range n).flatMap f=f s:=by
  intro n;induction n with
  | zero=>omega
  | succ n ih=>
    intro hi small;rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases eq:s=n
    · subst s;have blank_:(List.range n).flatMap f=[]:=by apply List.flatMap_eq_nil_iff.mpr;intro a h;have lt:=List.mem_range.mp h;exact small _ (by omega) (by omega)
      rw [blank_,List.nil_append]
    · rw [ih (by omega) (fun i h ne=>small i (by omega) ne),small _ (by omega) (Ne.symm eq),List.append_nil]

def pair (base code:Term k) (body:Family (k+2)):Family k:=
  .each base (.each (code.up.plus (.constant 1))
    (.branch ((line k).plus ((col k).times base.up.up)) code.up.up body .empty))

theorem pair_rows (base code:Term k) (body:Family (k+2)) (v:Fin k→ℕ) (a q:ℕ) (lt:a<base.eval v)
    (nat_:code.eval v=a+q*base.eval v):(pair base code body).rows v=body.rows (inside v a q):=by
  let B:=base.eval v;let C:=code.eval v;have positive:0<B:=(Nat.zero_le _).trans_lt lt
  have unary:q≤C:=by change q≤code.eval v;rw [nat_];exact (Nat.le_mul_of_pos_right q positive).trans (Nat.le_add_left _ _)
  have unique_ (i r:ℕ) (small:i<B) (eq:i+r*B=C):i=a ∧ r=q:=by
    have both:i+r*B=a+q*B:=eq.trans nat_
    have low:=congrArg (·%B) both;have high:=congrArg (·/B) both
    change (i+r*B)%B=(a+q*B)%B at low
    change (i+r*B)/B=(a+q*B)/B at high
    rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt lt] at low
    rw [Nat.add_mul_div_right _ _ positive,Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt small,Nat.div_eq_of_lt lt] at high
    exact ⟨low,by simpa only [Nat.zero_add] using high⟩
  let item:=fun i r:ℕ=>if i+r*B=C then body.rows (inside v i r) else []
  have expand:(pair base code body).rows v=(List.range B).flatMap (fun i=>(List.range (C+1)).flatMap (item i)):=by
    simp only [pair,Family.rows,Term.plus,Term.eval,Bin.eval,Term.lifted,Term.times_value]
    apply List.flatMap_congr;intro i _;apply List.flatMap_congr;intro r _
    change (if (line k).eval (inside v i r)+(col k).eval (inside v i r)*B=C then _ else [])=_
    rw [li,co];rfl
  rw [expand,one _ a B lt]
  · rw [one _ q (C+1) (by omega)]
    · exact if_pos nat_.symm
    · intro r _ ne;exact if_neg (fun h=>ne (unique_ a r lt h).2)
  · intro i il ne;apply List.flatMap_eq_nil_iff.mpr;intro r _;exact if_neg (fun h=>ne (unique_ i r il h).1)

def code (base:ℕ):(n:ℕ)→(Fin n→ℕ)→ℕ
  | 0,_=>0
  | n+1,v=>v 0+code base n (fun i=>v i.succ)*base

def codeTerm (base:Term k):(n:ℕ)→(Fin n→Term k)→Term k
  | 0,_=>.constant 0
  | n+1,v=>(v 0).plus ((codeTerm base n (fun i=>v i.succ)).times base)
theorem code_value (base:Term k) (n:ℕ) (ps:Fin n→Term k) (v:Fin k→ℕ):
    (codeTerm base n ps).eval v=code (base.eval v) n (fun i=>(ps i).eval v):=by
  induction n with
  | zero=>rfl
  | succ n ih=>change (ps 0).eval v+((codeTerm base n _).times base).eval v=_;rw [Term.times_value,ih];rfl

theorem code_bound (B:ℕ) (_nz:0<B) (n:ℕ) (v:Fin n→ℕ) (bounded:∀i,v i<B):code B n v<B^n:=by
  induction n with
  | zero=>exact Nat.zero_lt_one
  | succ n ih=>
    have h:=ih (fun i=>v i.succ) (fun i=>bounded i.succ)
    have hi:=bounded 0;have mul:=Nat.mul_le_mul_right B h
    rw [Nat.succ_mul] at mul;rw [pow_succ];change v 0+code B n (fun i=>v i.succ)*B<_;omega

end Paper7.CircuitBlocks.PackedReplay
#print axioms Paper7.CircuitBlocks.PackedReplay.pair_rows
#print axioms Paper7.CircuitBlocks.PackedReplay.code_bound

