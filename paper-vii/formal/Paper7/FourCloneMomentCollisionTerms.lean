import Paper7.FourCloneMomentConditionalMean

/-! Enumerate the ordered collision pairs and compile each pair
into one integer term. The deterministic coordinate scan reads
only its twelve public blocks, irrespective of the graph size. -/
noncomputable section
namespace Paper7.FourCloneMoment.CollisionTerms
open MainAverage LocalLaw Conditional
open scoped Classical BigOperators
variable {J A E C:Type} [Fintype J] [DecidableEq J] [Fintype A] [Inhabited A]
  [Fintype E] [DecidableEq C] {n q h:ℕ}
variable (keys:J≃Fin n) (alphabet:A≃Fin q)
def read: (Fin n→Fin q)≃(J→A):=keys.symm.arrowCongr alphabet.symm
variable (color:(J→A)→E→C) (support:E→Finset J)
def used (e f:E):Finset (Fin n):=(support e∪support f).map keys.toEmbedding
def localSeed (s:Finset (Fin n)) (v:s→Fin q) (j:J):A:=
  if h:keys j∈s then alphabet.symm (v ⟨keys j,h⟩) else default
def single (small:∀e,(support e).card≤h) (e f:E):Term n q (h+h) where
  used:=used keys support e f
  bound:=by rw [used,Finset.card_map];exact (Finset.card_union_le ..).trans (Nat.add_le_add (small _) (small _))
  value v:=if color (localSeed keys alphabet (used keys support e f) v) e=
      color (localSeed keys alphabet (used keys support e f) v) f then 1 else 0
def collisions (small:∀e,(support e).card≤h):List (Term n q (h+h)):=
  (Finset.univ:Finset (E×E)).toList.map (fun z=>single keys alphabet color support small z.1 z.2)
omit [Fintype J] [Fintype A] in
theorem count (small:∀e,(support e).card≤h):
    (collisions keys alphabet color support small).length=(Fintype.card E)^2:=by simp [collisions,pow_two]
omit [Fintype J] [Fintype A] [Fintype E] in
theorem at_ (sees:∀e,Sees (support e) (fun z=>color z e)) (small:∀e,(support e).card≤h)
    (x:Fin n→Fin q) (e f:E): (valueAt (single keys alphabet color support small e f) x:ℚ)=
    indicator (color (read keys alphabet x) e=color (read keys alphabet x) f):=by
  let z:=localSeed keys alphabet (used keys support e f) (fun i=>x i.val)
  have agreed(i:J) (hi:i∈support e∪support f):z i=read keys alphabet x i:=by
    have mem:keys i∈used keys support e f:=Finset.mem_map.mpr ⟨i,hi,rfl⟩
    simp only [z,localSeed,dif_pos mem];rfl
  have first:color z e=color (read keys alphabet x) e:=sees e _ _ (fun i hi=>agreed i (Finset.mem_union_left _ hi))
  have last_:color z f=color (read keys alphabet x) f:=sees f _ _ (fun i hi=>agreed i (Finset.mem_union_right _ hi))
  change ((if color z e=color z f then 1 else 0:ℤ):ℚ)=_
  simp [first,last_,indicator]
omit [Fintype J] [Fintype A] in
theorem whole_eq (sees:∀e,Sees (support e) (fun z=>color z e)) (small:∀e,(support e).card≤h) (x:Fin n→Fin q):
    (whole (collisions keys alphabet color support small) x:ℚ)=
    ∑e,∑f,indicator (color (read keys alphabet x) e=color (read keys alphabet x) f):=by
  unfold whole collisions
  rw [List.map_map,Finset.sum_map_toList];push_cast
  rw [Fintype.sum_prod_type];apply Finset.sum_congr rfl;intro e _;apply Finset.sum_congr rfl;intro f _
  exact at_ keys alphabet color support sees small x e f
end Paper7.FourCloneMoment.CollisionTerms
#print axioms Paper7.FourCloneMoment.CollisionTerms.whole_eq
