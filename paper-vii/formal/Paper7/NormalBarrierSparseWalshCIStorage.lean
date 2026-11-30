import Paper7.NormalBarrierSparseWalshCIObservations

/-! Materialized seed/flag arrays keep each transform table shared
over all bins and later rounds. The score runs explicitly through
the compressed address list and the seed list. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Storage
open QuadraticVerifier QuotientRecovery FastWalsh Decoding Finset
open scoped BigOperators

structure Rows (w : ℕ) (R : Type) where
  base : R
  bits : Vector R w

abbrev Store (d w : ℕ) (R : Type) := Vector (Rows w R) d

def fill (mk : Fin d→Option (Fin w)→R) : Store d w R := Vector.ofFn fun t=>
  ⟨mk t none,Vector.ofFn fun i=>mk t (some i)⟩
def access (S : Store d w R) (t : Fin d) (f : Option (Fin w)) : R :=
  let r:=S[t.val]'t.isLt
  match f with | none=>r.base | some i=>r.bits[i.val]'i.isLt

theorem stored (mk : Fin d→Option (Fin w)→R) (t : Fin d) (f : Option (Fin w)) :
    access (fill mk) t f=mk t f := by cases f <;> simp [fill,access]

noncomputable def files (C : X w→Bool) (H : Fin d→(X w→ₗ[F]X b)) :
    Store d w (Table ℤ b) := fill (fun t f=>(row C (H t) f).1)

def initial (files_ : Store d w (Table ℤ b)) : Data (Fin d) (X b) w :=
  fun t f j=>
    let z:=get (access files_ t f) j
    match f with | none=>z/2^b | some _=>z/(2*2^b)

theorem read_files (C : X w→Bool) (H : Fin d→(X w→ₗ[F]X b)) :
    initial (files C H)=observed (fun t i=>H t i) (walsh C) := by
  rw [←sensed]
  funext t f i;cases f <;> simp [initial,files,stored,sense]

def addresses (b : ℕ) := List.ofFn (numbered b)
def seeds (d : ℕ) := List.ofFn (fun i:Fin d=>i)

theorem address_unique (b : ℕ) : (addresses b).Nodup := List.nodup_ofFn.mpr (numbered b).injective

theorem address_full (b : ℕ) : (addresses b).toFinset=univ := by
  ext i;simp [addresses,(numbered b).surjective i]

theorem seed_full (i : Fin d) : i∈seeds d := List.mem_ofFn.mpr ⟨i,rfl⟩

def scoreRead (A : Data (Fin d) (X b) w) : ℤ :=
  ((seeds d).map fun t=>((addresses b).map (fun j=>|A t none j|)).sum).sum

theorem score_exact (A : Data (Fin d) (X b) w) : scoreRead A=score A := by
  unfold scoreRead score seeds addresses
  rw [Fintype.sum_prod_type,List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl;intro t _
  change ((List.ofFn (numbered b)).map (fun j=>|A t none j|)).sum=∑j,|A t none j|
  rw [List.map_ofFn,List.sum_ofFn]
  exact Equiv.sum_comp (numbered b) (fun j=>|A t none j|)

end Paper7.NormalBarrier.SparseWalshCI.Storage
#print axioms Paper7.NormalBarrier.SparseWalshCI.Storage.read_files
#print axioms Paper7.NormalBarrier.SparseWalshCI.Storage.score_exact
