import Paper7.NormalBarrierIPLayers

/-! A supplied basis of each actual local algebra is charged by its
own cardinality. The right factor contains the public linear readout
and real multiplication by the chosen basis element. -/

noncomputable section
namespace Paper7.NormalBarrier.IPPrecision
open scoped Matrix BigOperators
open Filtered
variable {R I K:Type*} [CommRing R]

theorem factors_terms {Z:Type*} [Fintype Z] (L:I→Z→R) (B:Z→K→R) (M:Matrix I K R)
    (h:∀i k,M i k=∑z,L i z*B z k) : Factors M (Fintype.card Z) := by
  let e := Fintype.equivFin Z
  refine ⟨fun i z => L i (e.symm z),fun z k => B (e.symm z) k,?_⟩
  ext i k
  exact (h i k).trans (Equiv.sum_comp e.symm (fun z => L i z*B z k)).symm

theorem free_entry {A H:Type*} [Ring A] [Algebra R A] [Fintype H]
    (e:Module.Basis H R A) (read:A→ₗ[R]R) (u v:A) :
    read (u*v)=∑h,e.repr u h*read (e h*v) := by
  conv_lhs => rw [←e.sum_repr u,Finset.sum_mul,map_sum]
  simp only [smul_mul_assoc,map_smul,smul_eq_mul]

theorem heterogeneous {J:Type*} [Fintype J] (d:J→ℕ) (A:J→Type*) [∀j,Ring (A j)]
    [∀j,Algebra R (A j)] (e:∀j,Module.Basis (Fin (d j)) R (A j)) (out:∀j,A j→ₗ[R]R)
    (u:∀j,I→A j) (v:∀j,K→A j) :
    Factors (Matrix.of fun i k => ∑j,out j (u j i*v j k)) (∑j,d j) := by
  let Z := (j:J) × Fin (d j)
  have n : Fintype.card Z=∑j,d j := by simp [Z,Fintype.card_sigma]
  rw [←n]
  apply factors_terms (Z := Z) (fun i z => (e z.1).repr (u z.1 i) z.2)
    (fun z k => out z.1 (e z.1 z.2*v z.1 k))
  intro i k
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun j _ => free_entry (e j) (out j) (u j i) (v j k))

theorem free_lower {V:Type} [LinearOrder V] [Fintype V] {G:Paper7.DNNF.Graph V} {S:Finset V}
    (M:Crossing.Matching G S) (p g:ℕ) (hp:0<p) {J:Type*} [Fintype J]
    (d:J→ℕ) (A:J→Type*) [∀j,Ring (A j)] [∀j,Algebra (ZMod (2^(p+g))) (A j)]
    (e:∀j,Module.Basis (Fin (d j)) (ZMod (2^(p+g))) (A j))
    (out:∀j,A j→ₗ[ZMod (2^(p+g))]ZMod (2^(p+g)))
    (u v:∀j,Dim M.edges→A j)
    (eq:∀i k,graphTable M p g i k=∑j,out j (u j i*v j k)) :
    budget M.edges.card p≤∑j,d j := by
  have h := heterogeneous d A e out u v
  have same : graphTable M p g=(Matrix.of fun i k => ∑j,out j (u j i*v j k)) := Matrix.ext eq
  rw [←same] at h
  exact (graph_least M p g hp).2 h

end Paper7.NormalBarrier.IPPrecision

#print axioms Paper7.NormalBarrier.IPPrecision.free_lower
