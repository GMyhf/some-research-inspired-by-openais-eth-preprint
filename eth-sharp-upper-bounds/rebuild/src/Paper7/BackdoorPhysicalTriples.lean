import Paper7.BackdoorCountStream
import Paper7.RegionTableCursor

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit
open Finset

structure Triple (n:ℕ) where
  first_:Fin n
  second:Fin n
  third:Fin n
  deriving DecidableEq

def Triple.at_ (t:Triple n):Fin 3→Fin n:=![t.first_,t.second,t.third]
def Triple.parts (t:Triple n):Finset (Fin n):={t.first_,t.second,t.third}
def Triple.distinct (t:Triple n):Prop:=t.first_≠t.second ∧ t.first_≠t.third ∧ t.second≠t.third
instance (t:Triple n):Decidable t.distinct:=inferInstanceAs (Decidable (_∧_∧_))

theorem Triple.points (t:Triple n) (i:Fin n):i∈t.parts ↔ ∃d:Fin 3,t.at_ d=i:=by
  constructor
  · intro h;rcases (show i=t.first_ ∨ i=t.second ∨ i=t.third by simpa [Triple.parts] using h) with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  · rintro ⟨d,rfl⟩;fin_cases d <;>simp [Triple.at_,Triple.parts]

def roster (n:ℕ):List (Triple n):=(List.finRange n).flatMap fun i=>(List.finRange n).flatMap fun j=>(List.finRange n).map fun k=>⟨i,j,k⟩

theorem member (t:Triple n):t∈roster n:=by
  obtain ⟨i,j,k⟩:=t
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩⟩

def occurrences (L:Input n r):List (Fin r×Support n):=(List.finRange r).flatMap fun j=>(L j).map fun U=>(j,U)

theorem occurs (L:Input n r) (j:Fin r) (U:Support n):(j,U)∈occurrences L ↔ U∈L j:=by
  constructor
  · intro h;obtain ⟨k,_,row⟩:=List.mem_flatMap.mp h;obtain ⟨V,hV,eq⟩:=List.mem_map.mp row;cases eq;exact hV
  · intro h;exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨U,h,rfl⟩⟩

def active (L:Input n r) (B:Support n) (t:Triple n):Bool:=
  decide t.distinct && decide (Disjoint t.parts B) && (occurrences L).any (fun q=>decide (t.parts⊆q.2))
def firstOpen (L:Input n r) (B:Support n):Option (Triple n):=(roster n).find? (active L B)
def Low (L:Input n r) (B:Support n):Prop:=∀j U,U∈L j → (U\B).card≤2

theorem on_ (L:Input n r) (B:Support n) (t:Triple n):
    active L B t=true ↔ t.distinct ∧ Disjoint t.parts B ∧ ∃j U,U∈L j ∧ t.parts⊆U:=by
  simp only [active,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  constructor
  · rintro ⟨⟨d,sep⟩,⟨⟨j,U⟩,present,sub⟩⟩;exact ⟨d,sep,j,U,(occurs L j U).mp present,sub⟩
  · rintro ⟨d,sep,j,U,present,sub⟩;exact ⟨⟨d,sep⟩,⟨(j,U),(occurs L j U).mpr present,sub⟩⟩

theorem Triple.three (t:Triple n) (d:t.distinct):t.parts.card=3:=by
  obtain ⟨x,y,z⟩:=t
  obtain ⟨xy,xz,yz⟩:=d
  change x≠y at xy;change x≠z at xz;change y≠z at yz
  simp [Triple.parts,xy,xz,yz]

theorem missed (L:Input n r) (B:Support n):firstOpen L B=none ↔ Low L B:=by
  constructor
  · intro empty j U mem
    by_contra! high
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩:=Finset.two_lt_card_iff.mp high
    let t:Triple n:=⟨x,y,z⟩
    have all_:t.parts⊆U\B:=by intro i hi;rcases (show i=x ∨ i=y ∨ i=z by simpa [t,Triple.parts] using hi) with rfl|rfl|rfl <;>assumption
    have live:= (on_ L B t).mpr ⟨⟨xy,xz,yz⟩,Disjoint.mono_left all_ Finset.sdiff_disjoint,j,U,mem,all_.trans Finset.sdiff_subset⟩
    exact List.find?_eq_none.mp empty t (member t) live
  · intro low;apply List.find?_eq_none.mpr;intro t _ yes
    obtain ⟨d,sep,j,U,mem,sub⟩:=(on_ L B t).mp yes
    have all_:t.parts⊆U\B:=fun i hi=>Finset.mem_sdiff.mpr ⟨sub hi,Finset.disjoint_left.mp sep hi⟩
    have size:=Finset.card_le_card all_;rw [t.three d] at size
    have bound:=low j U mem;omega

theorem witness (L:Input n r) (B T:Support n) (t:Triple n) (hit:firstOpen L B=some t) (low:Low L T):
    (∀d,t.at_ d∉B) ∧ ∃d,t.at_ d∈T:=by
  obtain ⟨diff,sep,j,U,mem,sub⟩:=(on_ L B t).mp (List.find?_some hit)
  refine ⟨fun d=>Finset.disjoint_left.mp sep ((t.points _).mpr ⟨d,rfl⟩),?_⟩
  by_contra! none_
  have all_:t.parts⊆U\T:=by
    intro i hi;refine Finset.mem_sdiff.mpr ⟨sub hi,?_⟩
    obtain ⟨d,rfl⟩:=(t.points i).mp hi;exact none_ d
  have atLeast:=Finset.card_le_card all_;rw [t.three diff] at atLeast;have small:=low j U mem;omega

end Paper7.QuadraticVerifier.BackdoorCount.Explicit
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.missed
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.witness

