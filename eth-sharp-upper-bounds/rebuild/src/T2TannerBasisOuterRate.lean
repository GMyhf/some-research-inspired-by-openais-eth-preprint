import T2TannerBasisInnerRate02

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh

structure ActualTannerInnerBudget where
  A : Nat
  a : Nat
  C : Nat
  e : Nat
  K : Nat
  h : Nat
  L : Nat
  b : Nat
  M : Nat
  f : Nat

def actualInnerWidth (s : AllEnd) := 6*s.rw+4+s.body.length+4

def ActualTannerInnerBudget.pointTime (r : ActualTannerInnerBudget) (s : AllEnd) :=
  r.C*(actualInnerWidth s+4)^r.e+r.M*(4*s.rw+s.body.length+3)^r.f

def ActualTannerInnerBudget.clock (r : ActualTannerInnerBudget) (s : AllEnd) (src : Word) :=
  let w := actualInnerWidth s
  r.A*(src.length+1)^r.a + 1 +
    (r.K*(w+w+1)^r.h+s.limit*(116*(w+1)+28*r.pointTime s)+1+r.L*(w+1)^r.b)

def ActualTannerInnerBudget.space (r : ActualTannerInnerBudget) (s : AllEnd) (src : Word) :=
  let w := actualInnerWidth s
  max (r.A*(src.length+1)^r.a)
    (max (max (r.K*(w+w+1)^r.h) (116*(w+1)+16*r.pointTime s)) (r.L*(w+1)^r.b))

/-- Attach the actual inner local verifier to the actual outer candidate
input/score ABI without dropping its time and tape-radius accounting. -/
theorem actual_local_outer_rate (k : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ r : ActualTannerInnerBudget, ∃ A a L b : Nat,
      ∀ s : OuterPoint k true,
        let P := A*(s.input.length+1)^a
        let inner := s.localInner
        ∃ u ≤ P+1+r.clock inner.packed.state inner.raw+1+L*2^b,
          FileCall.Returns Z o (Fields.word s.input)
            (Fields.word (mask 2 (acceptScore
              (rankedGood s.rowCount s.rowWidth s.threshold) s.n)))
            u (max (max P (r.space inner.packed.state inner.raw)) (L*2^b)) := by
  obtain ⟨D,d,A,a,C,e,K,h,L,b,M,f,verify⟩ := actual_local_inner_rate
  let r : ActualTannerInnerBudget := ⟨A,a,C,e,K,h,L,b,M,f⟩
  obtain ⟨Z,o,P,p,Q,q,compose⟩ := actual_outer_local_composition k D d
  refine ⟨Z,o,r,P,p,Q,q,?_⟩
  intro s
  obtain ⟨t,ht,run⟩ := verify s.localInner
  let W := r.space s.localInner.packed.state s.localInner.raw
  have bounded : t ≤ r.clock s.localInner.packed.state s.localInner.raw := ht
  obtain ⟨u,hu,result⟩ := compose s t W run
  refine ⟨u,hu.trans ?_,result⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left bounded _) 1) _

#print axioms actual_local_outer_rate
/-- Attach the actual inner graph verifier to the actual outer candidate
input/score ABI without dropping its time and tape-radius accounting. -/
theorem actual_graph_outer_rate (k : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ r : ActualTannerInnerBudget, ∃ A a L b : Nat,
      ∀ s : OuterPoint k false,
        let P := A*(s.input.length+1)^a
        let inner := s.graphInner
        ∃ u ≤ P+1+r.clock inner.packed.state inner.raw+1+L*2^b,
          FileCall.Returns Z o (Fields.word s.input)
            (Fields.word (mask 2 (acceptScore
              (goodStream s.rowWidth s.rowCount s.threshold) s.n)))
            u (max (max P (r.space inner.packed.state inner.raw)) (L*2^b)) := by
  obtain ⟨D,d,A,a,C,e,K,h,L,b,M,f,verify⟩ := actual_graph_inner_rate
  let r : ActualTannerInnerBudget := ⟨A,a,C,e,K,h,L,b,M,f⟩
  obtain ⟨Z,o,P,p,Q,q,compose⟩ := actual_outer_graph_composition k D d
  refine ⟨Z,o,r,P,p,Q,q,?_⟩
  intro s
  obtain ⟨t,ht,run⟩ := verify s.graphInner
  let W := r.space s.graphInner.packed.state s.graphInner.raw
  have bounded : t ≤ r.clock s.graphInner.packed.state s.graphInner.raw := ht
  obtain ⟨u,hu,result⟩ := compose s t W run
  refine ⟨u,hu.trans ?_,result⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left bounded _) 1) _

#print axioms actual_graph_outer_rate
end SharpETH.GeneralSender.ClauseBank

