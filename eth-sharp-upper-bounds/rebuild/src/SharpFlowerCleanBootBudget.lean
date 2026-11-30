import SharpFlowerCleanBoot
import SharpFlowerLocalPolynomial

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CleanBoot
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

private theorem size (x : BareRaw) (j : ℕ) :
    (x.live j).length≤3*(x.input.length+1) := by
  have a : (x.savedRows j).length≤x.rows.length := by
    unfold BareRaw.savedRows
    rw [List.length_reverse]
    exact (List.length_filter_le _ _).trans (List.length_take_le' _ _)
  have A : (records (x.savedRows j)).length≤(records x.rows).length := by
    rw [records_len,records_len]
    exact Nat.mul_le_mul_right _ a
  have B : (records (x.rows.drop j)).length≤(records x.rows).length := by
    rw [records_len,records_len,List.length_drop]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  simp only [BareRaw.live,cleanState,BareRaw.input,pair_length,tally,List.length_replicate]
  omega

private theorem tag : Prints BareRaw.input (fun x=> (!x.rows.isEmpty)::x.input) := by
  let s:=BareRaw.input
  have data : Prints s (fun x=>records x.rows) := snd_ _ _
  have flag : Prints s (fun x=>[!x.rows.isEmpty]) := by
    apply (data.ifEmpty (constant s [false]) (constant s [true])).congr
    intro x
    have exact_ : records x.rows=[] ↔ x.rows=[] := by
      cases x.rows with
      | nil => simp [records]
      | cons C rest =>
        change Fields.unary (bits C).length++(bits C++records rest)=[] ↔ _
        simp [Fields.unary]
    change (if (records x.rows).length=0 then [false] else [true])=[!x.rows.isEmpty]
    simp only [List.length_eq_zero_iff,exact_]
    cases x.rows <;> rfl
  exact flag.append (copy s)

/-- Total physically charged removal of tautological rows before source
minimalization. All active prefix costs are polynomial in the original
framed literal-mask input. -/
theorem actual_filter_poly :
    ∃ Z : Routine, ∃ A a K e B b C c J j P p U u : ℕ,
      ∀ x : BareRaw,
      let L:=x.input.length+1
      let Q:=72*(3*L+1)+28*(A*(3*L+2)^a)+64
      let clock := B*L^b + K*(6*L+1)^e + L*Q + C*(3*L+1)^c+2
      let cap := P*L^p+1+U*L^u+clock+J*L^j
      ∃ t≤cap, ∃ W≤cap,
        Z.takes x.input x.clean_.input t W := by
  obtain ⟨D,d,A,a,K,e,B,b,C,c,positive⟩ := nonempty_filter
  obtain ⟨I,i,J,j,empty⟩ := (copy BareRaw.input).returns
  let good : Routine := ⟨D,d⟩
  let blank : Routine := ⟨I,i⟩
  obtain ⟨M,U,u,route⟩ := marked blank good
  obtain ⟨Z,o,P,p,start⟩ := forward tag M.device M.out
  refine ⟨⟨Z,o⟩,A,a,K,e,B,b,C,c,J,j,P,p,U,u,?_⟩
  intro x
  let L:=x.input.length+1
  let Q:=72*(3*L+1)+28*(A*(3*L+2)^a)+64
  let clock := B*L^b+K*(6*L+1)^e+L*Q+C*(3*L+1)^c+2
  let cap := P*L^p+1+U*L^u+clock+J*L^j
  have branch : ∃ t≤clock+J*L^j, ∃ W≤clock+J*L^j,
      (if !x.rows.isEmpty then good else blank).takes x.input x.clean_.input t W := by
    by_cases no:x.rows=[]
    · have same : x.clean_.input=x.input := by
        simp [BareRaw.clean_,BareRaw.savedRows,BareRaw.input,no]
      rw [same,if_neg (show ¬((!x.rows.isEmpty)=true) by simp [no])]
      obtain ⟨t,ht,ret⟩ := empty x
      exact ⟨t,by change t≤J*L^j at ht;omega,t,by change t≤J*L^j at ht;omega,ret⟩
    · have pos : 0<x.rows.length := Nat.pos_of_ne_zero (fun z=>no (List.length_eq_zero_iff.mp z))
      have z : x.rows.isEmpty=false := Bool.eq_false_iff.mpr (fun e=>no (List.isEmpty_iff.mp e))
      rw [if_pos (show (!x.rows.isEmpty)=true by simp [z])]
      let N:=x.rows.length
      let T:=fun j=>A*((false::x.live j).length+1)^a
      let F:=K*((x.live 0).length+(x.live N).length+1)^e
      let R:=C*((x.live N).length+1)^c
      have n : N≤L := by
        have a : x.rows.length≤(records x.rows).length := by
          rw [records_len]
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left x.rows.length (show 1≤2*(2*x.vars)+1 by omega)
        unfold L BareRaw.input
        rw [pair_length]
        omega
      have each (m : ℕ) (_h:m<N) : T m≤A*(3*L+2)^a := by
        have r := size x m
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa only [List.length_cons] using Nat.add_le_add_right r 2) _)
      have bd := controller_tariff x.live T T N (3*L) (A*(3*L+2)^a)
        (fun m _=>size x m) each each
      have paid : spent x.live T N≤L*Q := bd.1.trans (Nat.mul_le_mul_right _ n)
      have space : spaceAt x.live T N≤Q := bd.2
      have q : Q≤L*Q := by
        have z : 1≤L := Nat.succ_le_succ (Nat.zero_le _)
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right Q z
      have high : F≤K*(6*L+1)^e := by
        have a := size x 0
        have b := size x N
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have post : R≤C*(3*L+1)^c := by
        have a := size x N
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      obtain ⟨t,ht,ret⟩ := positive x pos
      change t≤B*L^b+1+F+spent x.live T N+1+R at ht
      refine ⟨t,?_,max (B*L^b) (max (max F (spaceAt x.live T N)) R),?_,ret⟩
      · unfold clock
        omega
      · unfold clock
        exact max_le (by omega) (max_le (max_le (by omega) (by omega)) (by omega))
  obtain ⟨t,ht,W,hW,ret⟩ := branch
  obtain ⟨v,hv,reply⟩ := route (!x.rows.isEmpty) x.input x.clean_.input t W ret
  obtain ⟨s,hs,out⟩ := start x (Fields.word x.clean_.input) v _ reply
  have b : U*L^u+W≤U*L^u+clock+J*L^j := by omega
  refine ⟨s,?_,max (P*L^p) (U*L^u+W),?_,out⟩
  · change v≤U*L^u+t at hv
    change s≤P*L^p+1+v at hs
    change s≤cap
    unfold cap
    omega
  · change max (P*L^p) (U*L^u+W)≤cap
    exact max_le (by unfold cap;omega) (by unfold cap;omega)

open Paper7.MainSparse in
/-- Consequently the two real preprocessing passes produce the exact
OpenAI-style clean+minimal formula, rather than only a minimum antichain
of a hypothesized already-clean formula. -/
theorem source_normalize (x : BareRaw) (k : ℕ) :
    relabelRows (x.clean_.boot k).bitmap.rows=normalize (relabelRows x.rows) := by
  rw [RawBoot.actual_source_rows,show (x.clean_.boot k).raw=x.clean_.rows from rfl,exact_keep]
  rfl

#print axioms actual_filter_poly
#print axioms source_normalize
end ETHSharpOuter.SparseDfs.Flower.CleanBoot

