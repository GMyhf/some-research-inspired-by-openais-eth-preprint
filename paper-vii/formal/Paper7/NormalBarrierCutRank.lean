import Paper7.NormalBarrierCutPhase

/-! The rank used in the correlation theorem is the rank of the true
cross adjacency matrix. An induced crossing matching explicitly
embeds its binary cube into that matrix's image. -/

noncomputable section
namespace Paper7.NormalBarrier.Fourier
open scoped BigOperators
open DNNF Crossing QuadraticVerifier
variable {V:Type} [LinearOrder V] [Fintype V] {G:Graph V} {S:Finset V}

def leftEndpoint (M:Matching G S) (i:M.edges) : S := ⟨left i.val,(M.cross_props i).1⟩
def rightEndpoint (M:Matching G S) (i:M.edges) : ↥(Sᶜ:Finset V) := ⟨right i.val,Finset.mem_compl.mpr (M.cross_props i).2.1⟩

def injectBits (M:Matching G S) (x:Cube M.edges) (v:S) : F := ∑i:M.edges,if leftEndpoint M i=v then x i else 0

theorem minor_identity (M:Matching G S) (i j:M.edges) :
    graphMatrix G (leftEndpoint M i).val (rightEndpoint M j).val+
    graphMatrix G (rightEndpoint M j).val (leftEndpoint M i).val=if i=j then 1 else 0 := by
  rw [cross_edge]
  by_cases eq:i=j
  · subst j; simp [leftEndpoint,rightEndpoint,(M.cross_props i).2.2]
  · have no : right j.val∉G.adj (left i.val) := by
      intro e
      apply eq
      exact M.same_if_close (by simp [ends] : left i.val∈ends i.val)
        (by simp [ends] : right j.val∈ends j.val) (Finset.mem_insert_of_mem e)
    simp [leftEndpoint,rightEndpoint,eq,no]

theorem recover_bits (M:Matching G S) (x:Cube M.edges) (i:M.edges) :
    crossMap (graphMatrix G) S (injectBits M x) (rightEndpoint M i)=x i := by
  simp only [crossMap,LinearMap.coe_mk,AddHom.coe_mk,injectBits,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,minor_identity,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem matching_rank (M:Matching G S) : M.edges.card≤rank (crossMap (graphMatrix G) S) := by
  classical
  let A := crossMap (graphMatrix G) S
  let f : Cube M.edges→LinearMap.range A := fun x => ⟨A (injectBits M x),⟨_,rfl⟩⟩
  have inj : Function.Injective f := by
    intro a b eq; funext i
    have h := congrArg (fun v:LinearMap.range A => v.val (rightEndpoint M i)) eq
    exact (recover_bits M a i).symm.trans (h.trans (recover_bits M b i))
  letI := Fintype.ofFinite (LinearMap.range A)
  have size := Fintype.card_le_of_injective f inj
  rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.range A),ZMod.card] at size
  have sq : 2^M.edges.card≤2^rank A := by simpa [Cube] using size
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp sq

end Paper7.NormalBarrier.Fourier

#print axioms Paper7.NormalBarrier.Fourier.matching_rank
