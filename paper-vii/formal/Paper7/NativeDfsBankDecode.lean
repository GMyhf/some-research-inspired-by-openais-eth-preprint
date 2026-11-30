import Paper7.NativeDfsBankImage

namespace Paper7.NativeDfsBudget.Bank

theorem weight_site {q i v:ℕ} (hi:i<q) (hv:v<q):q≤weightsAt q i v ∧ weightsAt q i v<base q:=by
  have hi':=Nat.mul_le_mul_right q (show i+1≤q by omega)
  unfold base weightsAt;simp only [Nat.add_mul,Nat.one_mul] at hi';omega

theorem height {q h:ℕ} {ws:List ℕ} {ss:List Slot} (ok:Fits q ws ss) (small:h<q):
    image q ws ss h ↔ h=ss.length:=by
  obtain ⟨wl,wv,_,sv⟩:=ok
  constructor
  · rintro (yes|wt|cells)
    · exact yes
    · have low_:=(static_range (by omega) wv wt).1;omega
    · have low_:= (bank_range sv cells).1;have lo:q≤base q:=Nat.le_add_right _ _;omega
  · exact Or.inl

theorem weight {q i v:ℕ} {ws:List ℕ} {ss:List Slot} (ok:Fits q ws ss) (hi:i<q) (hv:v<q):
    image q ws ss (weightsAt q i v) ↔ ws[i]?=some v:=by
  obtain ⟨wl,wv,sl,sv⟩:=ok
  obtain ⟨lo,up⟩:=weight_site hi hv
  constructor
  · rintro (eq_|⟨j,w,found,addr⟩|cells)
    · omega
    · have hw:=wv w (List.mem_of_getElem? found)
      obtain ⟨rfl,rfl⟩:i=j ∧ v=w:=(read_weight hv hw).mp addr
      exact found
    · have low_:= (bank_range sv cells).1;omega
  · intro found;exact Or.inr (Or.inl ⟨i,v,found,rfl⟩)

theorem top {q i v:ℕ} {ws:List ℕ} {s:Slot} {ss:List Slot} (ok:Fits q ws (s::ss)) (hv:v<q)
    (f:Fin 3) (hi:i=ss.length):
    image q ws (s::ss) (field q i f.val v) ↔ v=(![s.budget,s.degree,s.cursor]:Fin 3→ℕ) f:=by
  subst i
  obtain ⟨wl,wv,sl,sv⟩:=ok
  have small:=sv s (by simp)
  have low_:start q ss.length≤field q ss.length f.val v:=by unfold field;omega
  have base_:base q≤start q ss.length:=Nat.le_add_right _ _
  have qlo:q≤base q:=Nat.le_add_right _ _
  have local_ : image q ws (s::ss) (field q ss.length f.val v) ↔
      liveCell q ss.length s (field q ss.length f.val v):=by
    constructor
    · rintro (eq_|wt|ct|cf)
      · omega
      · have h:=(static_range (by omega) wv wt).2;omega
      · exact ct
      · have h:=(bank_range (fun t h=>sv t (by simp [h])) cf).2;omega
    · intro ct;exact Or.inr (Or.inr (Or.inl ct))
  rw [local_]
  obtain ⟨bp,dm,cu⟩:=small
  fin_cases f <;>simp [liveCell,field] <;>omega

theorem floor_bound {q a:ℕ} {ws:List ℕ} {ss:List Slot} (ok:Fits q ws ss) (on:image q ws ss a):a<size q:=by
  obtain ⟨wl,wv,sl,sv⟩:=ok
  have lo:base q≤size q:=Nat.le_add_right _ _
  have more:q≤base q:=Nat.le_add_right _ _
  rcases on with ht|wt|cf
  · omega
  · exact (static_range (by omega) wv wt).2.trans_le lo
  · exact (bank_range sv cf).2.trans_le (start_mono _ (by omega))

end Paper7.NativeDfsBudget.Bank
#print axioms Paper7.NativeDfsBudget.Bank.top
