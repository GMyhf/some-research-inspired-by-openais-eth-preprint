import Paper7.NativeDfsBudgetSlots

/-! The complete DFS state is held in a fixed finite one-hot image.
Weights occupy disjoint static rows. The live stack has one triple
per depth; its top is immediately after the retained lower rows. -/
namespace Paper7.NativeDfsBudget
namespace Bank

def weightsAt (q i v:ℕ):ℕ:=q+i*q+v
def base (q:ℕ):ℕ:=q+q*q
def start (q i:ℕ):ℕ:=base q+(3*i)*q
def field (q i f v:ℕ):ℕ:=start q i+f*q+v
def size (q:ℕ):ℕ:=start q q

def liveCell (q i:ℕ) (s:Slot) (a:ℕ):Prop:=
  a=field q i 0 s.budget ∨ a=field q i 1 s.degree ∨ a=field q i 2 s.cursor
def data (q:ℕ) (ws:List ℕ) (a:ℕ):Prop:=∃i w,ws[i]?=some w ∧ a=weightsAt q i w
def frames (q:ℕ):List Slot→ℕ→Prop
  | [],_=>False
  | s::ss,a=>liveCell q ss.length s a ∨ frames q ss a
def image (q:ℕ) (ws:List ℕ) (ss:List Slot) (a:ℕ):Prop:=
  a=ss.length ∨ data q ws a ∨ frames q ss a

def Small (q:ℕ) (s:Slot):Prop:=s.budget<q ∧ s.degree+1<q ∧ s.cursor<q
def Fits (q:ℕ) (ws:List ℕ) (ss:List Slot):Prop:=
  ws.length+1<q ∧ (∀w∈ws,w<q) ∧ ss.length≤ws.length+1 ∧ ∀s∈ss,Small q s

theorem read_weight {q i v i' v':ℕ} (hv:v<q) (hv':v'<q):
    weightsAt q i v=weightsAt q i' v' ↔ i=i' ∧ v=v':=by
  constructor
  · unfold weightsAt;intro eq_
    have same:i*q+v=i'*q+v':=by omega
    have e:=congrArg (·/q) same
    rw [Nat.mul_comm i q,Nat.mul_comm i' q] at e
    simp only [Nat.mul_add_div (by omega:0<q),Nat.div_eq_of_lt hv,Nat.div_eq_of_lt hv',Nat.add_zero] at e
    exact ⟨e,by subst i';omega⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem row_range {q i a:ℕ} {s:Slot} (small:Small q s) (row:liveCell q i s a):
    start q i≤a ∧ a<start q (i+1):=by
  obtain ⟨hb,hm,hc⟩:=small
  rcases row with rfl|rfl|rfl <;>simp only [field,start,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.zero_mul,Nat.one_mul] <;>omega

theorem start_mono (q:ℕ) {i j:ℕ} (h:i≤j):start q i≤start q j:=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _

theorem static_range {q a:ℕ} {ws:List ℕ} (len:ws.length≤q) (vals:∀w∈ws,w<q)
    (read_:data q ws a):q≤a ∧ a<base q:=by
  obtain ⟨i,w,found,rfl⟩:=read_
  have hi:i<ws.length:=(List.getElem?_eq_some_iff.mp found).choose
  have hw:=vals w (List.mem_of_getElem? found)
  have plus:=Nat.mul_le_mul_right q (show i+1≤q by omega)
  unfold base weightsAt;simp only [Nat.add_mul,Nat.one_mul] at plus;omega

theorem bank_range {q a:ℕ} {ss:List Slot} (vals:∀s∈ss,Small q s) (read_:frames q ss a):
    base q≤a ∧ a<start q ss.length:=by
  induction ss with
  | nil=>exact False.elim read_
  | cons s ss ih=>
    rcases read_ with top|lower
    · have h:=row_range (vals s (by simp)) top
      exact ⟨(Nat.le_add_right _ _).trans h.1,h.2⟩
    · obtain ⟨lo,up⟩:=ih (fun t h=>vals t (by simp [h])) lower
      exact ⟨lo,up.trans_le (start_mono _ (by simp))⟩

theorem retained {q a:ℕ} {ws:List ℕ} {s:Slot} {ss:List Slot}
    (ok:Fits q ws (s::ss)):
    (q≤a ∧ a<start q ss.length ∧ image q ws (s::ss) a) ↔ data q ws a ∨ frames q ss a:=by
  obtain ⟨wl,wv,sl,sv⟩:=ok
  have lo:base q≤start q ss.length:=Nat.le_add_right _ _
  have more:q≤base q:=Nat.le_add_right _ _
  constructor
  · rintro ⟨qa,top,ht|wt|ct|cf⟩
    · simp only [List.length_cons] at ht sl;omega
    · exact Or.inl wt
    · exact False.elim ((not_lt_of_ge (row_range (sv s (by simp)) ct).1) top)
    · exact Or.inr cf
  · rintro (wt|cf)
    · obtain ⟨qa,up⟩:=static_range (by omega) wv wt
      exact ⟨qa,up.trans_le lo,Or.inr (Or.inl wt)⟩
    · obtain ⟨low_,up⟩:=bank_range (fun t h=>sv t (by simp [h])) cf
      exact ⟨more.trans low_,up,Or.inr (Or.inr (Or.inr cf))⟩

end Bank
end Paper7.NativeDfsBudget
#print axioms Paper7.NativeDfsBudget.Bank.retained
