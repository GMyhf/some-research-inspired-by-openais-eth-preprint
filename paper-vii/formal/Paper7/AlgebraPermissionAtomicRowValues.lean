import Paper7.AlgebraPermissionAtomicParts

/-! Exact interpretation of a sparse row in its supplied order. -/
namespace Paper7.AtomicRowValues
open Finset AtomicProgram AtomicSpan AtomicHistory AtomicCarry AtomicParts AtomicNecessity
variable {I:Type} [DecidableEq I] {w:I→ℕ}
def scale_ (A c:ℕ) (s:List (Bit w)):ℕ:=2^mu A c s.toFinset
def difference_ (A c:ℕ) (s:List (Bit w)) (x:Cube w):ℕ:=scale_ A c s-holes A c s x

theorem holes_fin (A c:ℕ) (s:List (Bit w)) (ns:s.Nodup) (x:Cube w):holes A c s x=deficit A c s.toFinset x:=by
  induction s with
  | nil=>simp [holes,deficit]
  | cons b s ih=>
    have good:=List.nodup_cons.mp ns
    have ne:b∉s.toFinset:=by simpa using good.1
    change absent A c b x+holes A c s x=_
    rw [ih good.2];simp [absent,deficit,ne]

theorem lows_fin (A c:ℕ) (s:List (Bit w)) (x:Cube w):lowProduct A c s x=(flag (low_ A c s.toFinset) x).toNat:=by
  induction s with
  | nil=>simp [lowProduct,low_,flag]
  | cons b s ih=>
    change exposed A c b x*lowProduct A c s x=_
    rw [ih]
    have split_:low_ A c (b::s).toFinset=(if idx b<A+max 1 c then insert b (low_ A c s.toFinset) else low_ A c s.toFinset):=by
      simp only [low_,List.toFinset_cons,Finset.filter_insert]
    rw [split_]
    by_cases high:A+max 1 c≤ idx b
    · have not_:¬idx b<A+max 1 c:=by omega
      simp [exposed,high,not_]
    · have lo:idx b<A+max 1 c:=by omega
      by_cases ib:b∈x <;> by_cases all_:low_ A c s.toFinset⊆x <;>
        simp [flag,exposed,high,lo,Finset.insert_subset_iff,ib,all_]

theorem room (A c:ℕ) (s:List (Bit w)) (ns:s.Nodup) (x:Cube w):holes A c s x≤scale_ A c s:=by
  rw [holes_fin _ _ _ ns]
  exact (feasible ..).trans (Nat.le_pow_clog (by decide:1<2) _)

theorem contribution (A c:ℕ) (s:List (Bit w)) (ns:s.Nodup) (x:Cube w):
    (difference_ A c s x-difference_ A c s x%scale_ A c s)*lowProduct A c s x=
    scale_ A c s*(flag s.toFinset x).toNat:=by
  let M:=scale_ A c s
  let d:=holes A c s x
  have B:d≤M:=room _ _ _ ns _
  have both_:high A c s.toFinset⊆x ∧ low_ A c s.toFinset⊆x ↔ s.toFinset⊆x:=by
    constructor
    · intro pair b hb;rcases le_or_gt (A+max 1 c) (idx b) with hi|lo
      · exact pair.1 (mem_filter.mpr ⟨hb,hi⟩)
      · exact pair.2 (mem_filter.mpr ⟨hb,lo⟩)
    · intro h;exact ⟨fun _ h'=>h (mem_filter.mp h').1,fun _ h'=>h (mem_filter.mp h').1⟩
  have hz:d=0 ↔ high A c s.toFinset⊆x:=by dsimp [d];rw [holes_fin _ _ _ ns,complete]
  rw [lows_fin]
  change (M-d-(M-d)%M)*(flag (low_ A c s.toFinset) x).toNat=M*(flag s.toFinset x).toNat
  by_cases h:high A c s.toFinset⊆x
  · by_cases lo:low_ A c s.toFinset⊆x <;> simp [flag,hz.mpr h,h,lo,←both_]
  · have ne:d≠0:=fun z=>h (hz.mp z)
    have lt:M-d<M:=by omega
    simp [Nat.mod_eq_of_lt lt,flag,←both_,h]

#print axioms contribution
end Paper7.AtomicRowValues
