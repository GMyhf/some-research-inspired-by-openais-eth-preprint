import Paper7.NativeRationalPrimePairFile
import Paper7.NativeRationalPrimeOutputSize
import Paper7.AlgebraNativeNetwork
import Paper7.NativeGraphOriginalSource

namespace Paper7.NativeRationalPrimeStar
open scoped BigOperators

noncomputable def graph (d:ℕ):NativeNetwork.Net ℚ where
  E:=Fin d
  V:=Fin 1
  W:=Fin d
  eFinite:=inferInstance
  vFinite:=inferInstance
  wFinite:=inferInstance
  left _:=0
  right:=id
  lval _ σ:=center σ
  rval _ _:=1
  llocal _ _ _ same:=congrArg center (funext (fun i=>same i (Subsingleton.elim _ _)))
  rlocal _ _ _ _:=rfl

theorem graph_value (d:ℕ):NativeNetwork.contraction (graph d)=reciprocalSum (primesBelow d):=by
  unfold NativeNetwork.contraction
  simp only [graph,Fin.prod_univ_one,Finset.prod_const_one,mul_one]
  convert exact_sum d using 1
  apply Finset.sum_congr
  · ext x
    simp only [Finset.mem_univ]
  · intro x _
    rfl

theorem graph_denominator (d:ℕ):
    (NativeNetwork.contraction (graph d)).den=∏p∈primesBelow d,p:=by
  rw [graph_value]
  exact denominator _ (fun p hp=>(Finset.mem_filter.mp hp).2)

theorem graph_output_bits (d:ℕ) (large:3≤d):
    2^(d-1)<d*(NativeNetwork.contraction (graph d)).den.size:=by
  rw [graph_value]
  exact denominator_bits d large

theorem center_degree (d:ℕ) (v:(graph d).V):
    Nat.card {e:(graph d).E // (graph d).left e=v}=d:=by
  change Nat.card {e:Fin d // (0:Fin 1)=v}=d
  let e:{e:Fin d // (0:Fin 1)=v}≃Fin d:=
    { toFun:=Subtype.val,invFun:=fun i=>⟨i,Subsingleton.elim _ _⟩,
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl }
  exact (Nat.card_congr e).trans (Nat.card_fin d)

theorem leaf_degree (d:ℕ) (v:(graph d).W):
    Nat.card {e:(graph d).E // (graph d).right e=v}=1:=by
  change Nat.card {e:Fin d // e=v}=1
  exact Nat.card_unique

def graphFile (d:ℕ):List Bool:=
  NativeGraphTrial.rawEdges (fun _:Fin d=>(0:Fin 1)) id (fun _=>false) (fun _=>false)

theorem graphFile_length (d:ℕ):(graphFile d).length=d*(d.size+3):=by
  rw [graphFile,NativeGraphTrial.raw_size]
  have one:Nat.size 1=1:=Nat.size_one
  rw [one]
  congr 1
  omega

theorem graphFile_bound (d:ℕ):(graphFile d).length≤4*(d+1)^2:=by
  rw [graphFile_length]
  have s:d.size≤d:=Nat.size_le.mpr Nat.lt_two_pow_self
  nlinarith

end Paper7.NativeRationalPrimeStar
#print axioms Paper7.NativeRationalPrimeStar.graph_value
#print axioms Paper7.NativeRationalPrimeStar.graph_output_bits
#print axioms Paper7.NativeRationalPrimeStar.graphFile_bound
