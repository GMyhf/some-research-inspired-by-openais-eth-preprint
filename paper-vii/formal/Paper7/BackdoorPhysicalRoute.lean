import Paper7.BackdoorPhysicalTriples

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit
open Finset

/-- One trit identifies the selected vertex of the first uncovered edge.
Forbidden choices immediately kill the path. -/
def hop (L:Input n r) (allow:Support n) (d:Fin 3):Option (Support n)→Option (Support n)
  | none=>none
  | some B=>match firstOpen L B with
    | none=>some B
    | some t=>let i:=t.at_ d;if i∈allow then some (insert i B) else none

def route (L:Input n r) (allow:Support n) (B:Option (Support n)):List (Fin 3)→Option (Support n)
  | []=>B
  | d::ds=>route L allow (hop L allow d B) ds

def output (L:Input n r):Option (Support n)→Option (Support n)
  | none=>none
  | some B=>if (firstOpen L B).isNone then some B else none

theorem dead (L:Input n r) (allow:Support n) (ds:List (Fin 3)):route L allow none ds=none:=by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>exact ih

theorem settled (L:Input n r) (allow B:Support n) (ds:List (Fin 3)) (done_:firstOpen L B=none):
    route L allow (some B) ds=some B:=by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>simpa only [route,hop,done_] using ih

theorem hop_effect (L:Input n r) (allow B A:Support n) (d:Fin 3) (old:B⊆allow) (ok:hop L allow d (some B)=some A):
    B⊆A ∧ A⊆allow ∧ A.card≤B.card+1:=by
  cases hit:firstOpen L B with
  | none=>simp only [hop,hit,Option.some.injEq] at ok;subst A;exact ⟨Subset.rfl,old,Nat.le_succ _⟩
  | some t=>
    by_cases valid:t.at_ d∈allow
    · simp only [hop,hit,if_pos valid,Option.some.injEq] at ok;subst A
      exact ⟨subset_insert ..,insert_subset valid old,card_insert_le ..⟩
    · simp only [hop,hit,if_neg valid] at ok;cases ok

theorem route_sound (L:Input n r) (allow B A:Support n) (ds:List (Fin 3))
    (old:B⊆allow) (ok:route L allow (some B) ds=some A):
    B⊆A ∧ A⊆allow ∧ A.card≤B.card+ds.length:=by
  induction ds generalizing B with
  | nil=>change some B=some A at ok;cases ok;exact ⟨Subset.rfl,old,le_refl _⟩
  | cons d ds ih=>
    rw [route] at ok
    cases hop_:hop L allow d (some B) with
    | none=>rw [hop_,dead] at ok;cases ok
    | some C=>
      rw [hop_] at ok;obtain ⟨a,b,c⟩:=hop_effect L allow B C d old hop_
      obtain ⟨cc,perm,sz⟩:=ih C b ok
      exact ⟨a.trans cc,perm,by simp only [List.length_cons];omega⟩

theorem feasible_path (L:Input n r) (allow T B:Support n) (b:ℕ) (permit:T⊆allow) (low:Low L T) (current:B⊆T)
    (room:T.card≤B.card+b):
    ∃ds:List (Fin 3),ds.length=b ∧ ∃E,route L allow (some B) ds=some E ∧ Low L E:=by
  induction b generalizing B with
  | zero=>
    have same:B=T:=Finset.eq_of_subset_of_card_le current (by omega)
    exact ⟨[],rfl,B,rfl,same ▸ low⟩
  | succ b ih=>
    cases e:firstOpen L B with
    | none=>exact ⟨List.replicate (b+1) 0,List.length_replicate,B,settled L allow B _ e,(missed L B).mp e⟩
    | some t=>
      obtain ⟨unused,d,inTarget⟩:=witness L B T t e low
      let i:=t.at_ d;let E:=insert i B
      have fresh:i∉B:=unused d
      have size:E.card=B.card+1:=card_insert_of_notMem fresh
      have allowed:i∈allow:=permit inTarget
      have next:E⊆T:=insert_subset inTarget current
      obtain ⟨ds,len,G,run_,valid⟩:=ih E next (by omega)
      refine ⟨d::ds,by rw [List.length_cons,len],G,?_,valid⟩
      change t.at_ d∈allow at allowed
      simpa only [route,hop,e,if_pos allowed] using run_

theorem output_iff (L:Input n r) (a:Option (Support n)) (B:Support n):output L a=some B ↔ a=some B ∧ Low L B:=by
  cases a with
  | none=>simp [output]
  | some A=>cases eq:firstOpen L A with
    | none=>simp only [output,eq,Option.isNone_none,if_true,Option.some.injEq];exact ⟨fun h=>h ▸ ⟨rfl,(missed L A).mp eq⟩,And.left⟩
    | some t=>
      simp only [output,eq,Option.isNone_some,Bool.false_eq_true,if_false,reduceCtorEq,Option.some.injEq,false_iff]
      rintro ⟨rfl,low⟩;rw [(missed L A).mpr low] at eq;cases eq

theorem plan_iff (L:Input n r) (allow:Support n) (b:ℕ):
    (∃ds:List (Fin 3),ds.length=b ∧ (output L (route L allow (some ∅) ds)).isSome) ↔
    ∃T:Support n,T⊆allow ∧ T.card≤b ∧ Low L T:=by
  constructor
  · rintro ⟨ds,len,hit⟩;obtain ⟨T,yes⟩:=Option.isSome_iff_exists.mp hit
    obtain ⟨visited,low⟩:=(output_iff L _ T).mp yes
    obtain ⟨_,perm,sz⟩:=route_sound L allow ∅ T ds (empty_subset _) visited
    exact ⟨T,perm,by simpa only [card_empty,Nat.zero_add,len] using sz,low⟩
  · rintro ⟨T,perm,size,low⟩
    obtain ⟨ds,len,E,visited,small⟩:=feasible_path L allow T ∅ b perm low (empty_subset _) (by simpa using size)
    have found:output L (route L allow (some ∅) ds)=some E:=(output_iff L _ E).mpr ⟨visited,small⟩
    exact ⟨ds,len,Option.isSome_iff_exists.mpr ⟨E,found⟩⟩

end Paper7.QuadraticVerifier.BackdoorCount.Explicit
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.plan_iff

