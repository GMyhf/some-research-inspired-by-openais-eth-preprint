import Paper7.NormalBarrierMatchBox
import Paper7.NormalBarrierSubsetOrder
import Paper7.AlgebraConsequences

/-! Graph-to-rank theorem for the actual owner cut. Each side sees only
its own pinned assignments. We extract the triangular table for every
signed zero-support realization and the diagonal middle layer in the
native truncated coefficient ring. -/

noncomputable section
namespace Paper7.NormalBarrier.Crossing
open DNNF AlgebraCapacity
open scoped BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] {G:Graph V} {S:Finset V} {h:ℕ}

structure SupportRep (G:Graph V) (S:Finset V) (R:Type*) [CommRing R] (h:ℕ) where
  rows : (S→Bool)→Fin h→R
  columns : Fin h→(↥(Sᶜ:Finset V)→Bool)→R
  correct : ∀x:V→Bool,cutValue rows columns (fun i => x i.val) (fun j => x j.val)≠0 ↔ G.pos x

variable {R:Type*} [CommRing R]
def SupportRep.leftTable (Z:SupportRep G S R h) (M:Matching G S) (U:Finset M.edges) :=
  Z.rows (fun v:S => sideTable (fun p => left p.val) (rowBit M U) true v.val)
def SupportRep.rightTable (Z:SupportRep G S R h) (M:Matching G S) (s:Fin h) (T:Finset M.edges) :=
  Z.columns s (fun v:↥(Sᶜ:Finset V) => sideTable (fun p => right p.val) (colBit M T) true v.val)

theorem SupportRep.subset_support (Z:SupportRep G S R h) (M:Matching G S) (U T:Finset M.edges) :
    cutValue (Z.leftTable M) (Z.rightTable M) U T≠0 ↔ U⊆T := by
  let x := rowBit M U
  let y := colBit M T
  have l : (fun v:S => M.box x y true v.val)=(fun v:S => sideTable (fun p => left p.val) x true v.val) := by
    funext v; simp [Matching.box,mix,v.property]
  have r : (fun v:↥(Sᶜ:Finset V) => M.box x y true v.val)=(fun v:↥(Sᶜ:Finset V) => sideTable (fun p => right p.val) y true v.val) := by
    funext v; simp [Matching.box,mix,Finset.mem_compl.mp v.property]
  have support := (Z.correct (M.box x y true)).trans (M.subset_box U T)
  rw [l,r] at support
  exact support

def SupportRep.triLeft (Z:SupportRep G S R h) (M:Matching G S) (i:Fin (2^Fintype.card M.edges)) :=
  Z.leftTable M ((order M.edges).symm i)
def SupportRep.triRight (Z:SupportRep G S R h) (M:Matching G S) (s:Fin h) (i:Fin (2^Fintype.card M.edges)) :=
  Z.rightTable M s ((order M.edges).symm i)

theorem SupportRep.triangular (Z:SupportRep G S R h) (M:Matching G S) :
    (∀ i j : Fin (2^Fintype.card M.edges), j < i → cutValue (Z.triLeft M) (Z.triRight M) i j=0) ∧
      ∀i,cutValue (Z.triLeft M) (Z.triRight M) i i≠0 := by
  constructor
  · intro i j small; by_contra nz
    exact below small ((Z.subset_support M _ _).mp nz)
  · exact fun i => (Z.subset_support M _ _).mpr (Finset.Subset.refl _)

theorem finite_rank [Fintype R] (Z:SupportRep G S R h) (M:Matching G S) :
    2^(2^M.edges.card)≤Fintype.card R^h := by
  obtain ⟨upper,nz⟩ := Z.triangular M
  simpa using triangular_nonzero_bound (Z.triLeft M) (Z.triRight M) upper nz

theorem principal_rank [Fintype R] (Z:SupportRep G S R h) (M:Matching G S) :
    (∏i,Nat.card (Set.range (fun x:R => cutValue (Z.triLeft M) (Z.triRight M) i i*x)))≤Fintype.card R^h :=
  triangular_principal_product (Z.triLeft M) (Z.triRight M) (Z.triangular M).1

theorem field_rank {K:Type*} [Field K] (Z:SupportRep G S K h) (M:Matching G S) : 2^M.edges.card≤h := by
  obtain ⟨upper,nz⟩ := Z.triangular M
  simpa using triangular_field_bound (Z.triLeft M) (Z.triRight M) upper nz

theorem valuation_rank {p:ℕ} (Z:SupportRep G S (ZMod (2^p)) h) (M:Matching G S) :
    ∑i,(p-padicValNat 2 (cutValue (Z.triLeft M) (Z.triRight M) i i).val)≤p*h :=
  binary_triangular_valuation_bound _ _ (Z.triangular M).1 (Z.triangular M).2

theorem jet_middle {D K:Type*} [CommRing D] [Field K] {p ell:ℕ}
    (word:CoefficientWord D K p) (positive:0<ell) (Z:SupportRep G S (Jet D ell) h) (M:Matching G S) (a:ℕ) :
    M.edges.card.choose a≤h*min p ell := by
  let k := Fintype.card M.edges
  let relabel := (Fintype.equivFin M.edges).symm.toEmbedding
  let L := fun (U:Finset (Fin k)) => Z.leftTable M (U.map relabel)
  let B := fun s (T:Finset (Fin k)) => Z.rightTable M s (T.map relabel)
  have hs (U T:Finset (Fin k)) : cutValue L B U T≠0↔U⊆T :=
    (Z.subset_support M _ _).trans Finset.map_subset_map
  simpa [k] using subset_layer_bound word positive a L B hs

theorem jet_triangle {D K:Type*} [CommRing D] [Field K] [Finite D] [Finite K] {p ell:ℕ}
    (word:CoefficientWord D K p) (size:Nat.card D=Nat.card K^p) (positive:0<ell)
    (Z:SupportRep G S (Jet D ell) h) (M:Matching G S) : 2^M.edges.card≤h*(p*ell) := by
  have tab := Z.triangular M
  simpa using (jet_triangular_iff word size positive _ h).mp ⟨Z.triLeft M,Z.triRight M,tab⟩

theorem field_family (m:ℕ) (hm:0<m) :
    ∃G:Graph (Fin (4*m)),(∀v,(G.adj v).card≤64) ∧
      ∀S,Balanced (4*m) S→∃k,4*m≤99840*k ∧
        ∀(K:Type*) [Field K] (h:ℕ),SupportRep G S K h→2^k≤h := by
  obtain ⟨G,deg,all⟩ := family m hm
  refine ⟨G,deg,?_⟩
  intro S bal; obtain ⟨M,big⟩ := all S bal
  exact ⟨M.edges.card,big,fun K _ r Z => field_rank Z M⟩

end Paper7.NormalBarrier.Crossing

#print axioms Paper7.NormalBarrier.Crossing.field_family
#print axioms Paper7.NormalBarrier.Crossing.principal_rank
#print axioms Paper7.NormalBarrier.Crossing.jet_middle
