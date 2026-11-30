import Paper7.NativeDfsBankDecode

/-! The transition inspects just the top triple and the immutable
weight at that depth. An absent weight terminates a leaf. Each event
may be consumed before the top row is cleared. -/
namespace Paper7.NativeDfsBudget.Bank

def fallback (ws:List ℕ) (j:ℕ):ℕ:=ws[j]?.getD 0
def chosen (q D d w:ℕ) (old:ℕ→Prop):Prop:=
  if d<D then old (weightsAt q d w) else w=0

def action (q D h:ℕ) (s:Slot) (w a:ℕ) (old:ℕ→Prop):Prop:=
  let d:=h-1
  (q≤a ∧ a<start q d ∧ old a) ∨
    if d<D ∧ s.cursor≤s.degree then
      let parent:Slot:={s with cursor:=s.cursor+1}
      if w*s.cursor≤s.budget then
        a=h+1 ∨ liveCell q d parent a ∨ liveCell q h ⟨s.budget-w*s.cursor,s.degree-s.cursor,0⟩ a
      else a=h ∨ liveCell q d parent a
    else a=d

theorem fetched {q d w:ℕ} {ws:List ℕ} {ss:List Slot} (ok:Fits q ws ss) (hd:d<q) (hw:w<q):
    chosen q ws.length d w (image q ws ss) ↔ w=fallback ws d:=by
  by_cases live:d<ws.length
  · simp only [chosen,if_pos live,weight ok hd hw,fallback,List.getElem?_eq_getElem live,Option.getD_some,Option.some.injEq,eq_comm]
  · have gone:ws[d]?=none:=List.getElem?_eq_none (by omega)
    simp only [chosen,if_neg live,fallback,gone,Option.getD_none]

theorem fallback_small {q:ℕ} {ws:List ℕ} (vals:∀w∈ws,w<q) (pos:0<q) (d:ℕ):fallback ws d<q:=by
  unfold fallback;cases h:ws[d]? with
  | none=>exact pos
  | some w=>exact vals w (List.mem_of_getElem? h)

theorem action_step {q:ℕ} {ws:List ℕ} {s:Slot} {ss:List Slot} (ok:Fits q ws (s::ss)) (a:ℕ):
    action q ws.length (ss.length+1) s (fallback ws ss.length) a (image q ws (s::ss)) ↔
      image q ws (stackStep ws (s::ss)) a:=by
  have lower:=retained (a:=a) ok
  obtain ⟨wl,wv,sl,sv⟩:=ok
  cases eq_:ws.drop ss.length with
  | nil=>
    have bound:ws.length≤ss.length:=List.drop_eq_nil_iff.mp eq_
    simp only [action,Nat.add_sub_cancel_right,show ¬ss.length<ws.length by omega,false_and,if_false,
      lower,stackStep,eq_]
    rw [image]
    tauto
  | cons w tail=>
    have live:ss.length<ws.length:=by
      have l:=congrArg List.length eq_;simp only [List.length_drop,List.length_cons] at l;omega
    have fw:fallback ws ss.length=w:=by
      have e:=congrArg List.head? eq_
      simp only [List.head?_drop,List.head?_cons] at e
      simp only [fallback,e,Option.getD_some]
    simp only [action,Nat.add_sub_cancel_right,live,true_and,lower,stackStep,eq_,fw]
    by_cases yes:s.cursor≤s.degree
    · by_cases fit:w*s.cursor≤s.budget
      · simp only [if_pos yes,if_pos fit,image,frames,List.length_cons];tauto
      · simp only [if_pos yes,if_neg fit,image,frames,List.length_cons];tauto
    · simp only [if_neg yes,image];tauto

def transition (q D:ℕ) (old:ℕ→Prop) (a:ℕ):Prop:=
  (old 0 ∧ old a) ∨ ∃h<q,∃p<q,∃m<q,∃c<q,∃w<q,
    0<h ∧ old h ∧ old (field q (h-1) 0 p) ∧ old (field q (h-1) 1 m) ∧
    old (field q (h-1) 2 c) ∧ chosen q D (h-1) w old ∧ action q D h ⟨p,m,c⟩ w a old

theorem executed {q:ℕ} {ws:List ℕ} {ss:List Slot} (ok:Fits q ws ss) (a:ℕ):
    transition q ws.length (image q ws ss) a ↔ image q ws (stackStep ws ss) a:=by
  have wl:=ok.1;have sv:=ok.2.2.2;have sl:=ok.2.2.1;have wv:=ok.2.1
  have pos:0<q:=by omega
  cases ss with
  | nil=>
    constructor
    · rintro (old|⟨h,hh,p,_,m,_,c,_,w,_,nz,head_,_⟩)
      · exact old.2
      · have zero: h=0:=(height ok hh).mp head_
        omega
    · intro old;exact Or.inl ⟨Or.inl rfl,old⟩
  | cons s ss=>
    let H:=ss.length+1
    have ht:H<q:=by simp only [List.length_cons] at sl;dsimp [H];omega
    have ht0:0<H:=Nat.zero_lt_succ _
    have depth:H-1=ss.length:=Nat.add_sub_cancel_right _ _
    have ⟨bp,dm,cu⟩:=sv s (by simp)
    have boundW:=fallback_small wv pos ss.length
    obtain ⟨sb,sd,sc⟩:=s
    simp only at bp dm cu
    constructor
    · rintro (⟨old,_⟩|⟨h,hh,p,hp,m,hm,c,hc,w,hw,nz,rh,rp,rm,rc,rw_,next_⟩)
      · have never:= (height ok pos).mp old;simp at never
      · have e:h=H:=(height ok hh).mp rh
        subst h
        have ep:p=sb:=(top ok hp 0 depth).mp rp
        have em:m=sd:=(top ok hm 1 depth).mp rm
        have ec:c=sc:=(top ok hc 2 depth).mp rc
        have ew:w=fallback ws ss.length:=by
          rw [depth] at rw_
          exact (fetched ok (by omega) hw).mp rw_
        subst p m c w
        exact (action_step ok a).mp next_
    · intro result;right
      refine ⟨H,ht,sb,bp,sd,by omega,sc,cu,fallback ws ss.length,boundW,ht0,(height ok ht).mpr rfl,
        (top ok bp 0 depth).mpr rfl,(top ok (by omega) 1 depth).mpr rfl,(top ok cu 2 depth).mpr rfl,?_,
        (action_step ok a).mpr result⟩
      rw [depth];exact (fetched ok (by omega) boundW).mpr rfl

end Paper7.NativeDfsBudget.Bank
#print axioms Paper7.NativeDfsBudget.Bank.executed
