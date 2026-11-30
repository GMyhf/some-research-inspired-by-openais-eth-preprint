import Paper7.AlgebraOneTape

/-! Arbitrary fixed placement of the independent signs into distinct
integer tape cells. The two private half tapes can rerun a halting
computation on the merged data using only binary handoff messages. -/

namespace Paper7.TapeInput
open OneTape PrivateMessages FourierProtocol PositiveProtocol PositiveRectangles TourSampling
open scoped Classical BigOperators
variable {b n:ℕ} {Γ:Type}
abbrev Edge (n:ℕ):=CopyCuts.Edge (n+1)
abbrev Data (n:ℕ):=PositiveRectangles.Arc n→Bool
variable (loc:Edge n ↪ ℤ) (fixed:ℤ→Γ) (ink:Edge n→Bool→Γ)

noncomputable def tape (g:Data n) (p:ℤ):Γ:=
  if h:∃e,loc e=p then ink h.choose (g h.choose.val) else fixed p
noncomputable def colour (h:ℤ) (e:PositiveRectangles.Arc n):Bool:=
  if ne:HCSwitch.loopless (n+1) e.1 e.2=true then side h (loc ⟨e,ne⟩) else false

theorem at_edge (h:ℤ) (e:Edge n):colour loc h e.val=side h (loc e):=by simp [colour,e.property]

def merge (C:Data n) (x y:Data n) (e:PositiveRectangles.Arc n):=if C e then x e else y e

theorem owns (h:ℤ) (x y:Data n) (p:ℤ) :
    tape loc fixed ink (merge (colour loc h) x y) p=
      if side h p then tape loc fixed ink x p else tape loc fixed ink y p:=by
  unfold tape
  by_cases elem:∃e,loc e=p
  · simp only [dif_pos elem,merge,at_edge,elem.choose_spec]
    cases side h p <;> rfl
  · simp [elem]

variable (start:ℤ) (init:Bits b)
noncomputable def config (g:Data n):Config b Γ:=⟨⟨start,tape loc fixed ink g⟩,init⟩
def contains (g:Data n):Prop:=∃f:TourSampling.Cycle n,∀v,g (v,f.val v)=true

theorem mixed_accepts (C:Data n) (p q:TourSampling.Cycle n):
    contains (merge C (localData C true p) (localData C false q)) ↔
      Accept (localData C true p) (localData C false q):=by
  unfold contains Accept;apply exists_congr;intro f;apply forall_congr';intro v
  cases e:C (v,f.val v) <;> simp [merge,localData,e]

def adjacency (p:TourSampling.Cycle n) (e:PositiveRectangles.Arc n):=decide (p.val e.1=e.2)

theorem same (C:Data n) (p:TourSampling.Cycle n):
    merge C (localData C true p) (localData C false p)=adjacency p:=by
  funext e;cases h:C e <;> simp [merge,adjacency,localData,h]

variable (δ:Machine b Γ) (E:(g:Data n)→Execution δ (config loc fixed ink start init g))

noncomputable def limit:ℕ:=Finset.univ.sup (fun g=>(E g).steps)
theorem enough (g:Data n):(E g).steps≤limit loc fixed ink start init δ E:=Finset.le_sup (f:=fun i=>(E i).steps) (Finset.mem_univ g)

noncomputable def leftMem (h:ℤ) (g:Data n):Memory Γ:=
  ⟨if side h start then start else entry h true,tape loc fixed ink g⟩
noncomputable def rightMem (h:ℤ) (g:Data n):Memory Γ:=
  ⟨if side h start then entry h false else start,tape loc fixed ink g⟩

noncomputable def tree (h:ℤ):Protocol n:=
  let T:=limit loc fixed ink start init δ E
  protocol (segment δ h true T) (segment δ h false T) T (side h start) init
    (leftMem loc fixed ink start h) (rightMem loc fixed ink start h)

theorem faithful (h:ℤ) (x y:Data n):
    let T:=tree loc fixed ink start init δ E h
    let e:=E (merge (colour loc h) x y)
    T.eval x y=e.answer ∧ length T x y≤(b+1)*e.crossings h+2:=by
  let s:=side h start
  let B:=limit loc fixed ink start init δ E
  let g:=merge (colour loc h) x y
  let c:=config loc fixed ink start init g
  let l:=leftMem loc fixed ink start h x
  let r:=rightMem loc fixed ink start h y
  have bound:(E g).steps≤B:=enough loc fixed ink start init δ E g
  have L:agrees h true l c:=by intro p hp;change tape loc fixed ink x p=tape loc fixed ink g p;rw [owns,hp];rfl
  have R:agrees h false r c:=by intro p hp;change tape loc fixed ink y p=tape loc fixed ink g p;rw [owns,hp];rfl
  have actual:=simulated (segment δ h true B) (segment δ h false B) B s init
    (leftMem loc fixed ink start h) (rightMem loc fixed ink start h) x y
  change (tree loc fixed ink start init δ E h).eval x y=(run (segment δ h true B) (segment δ h false B) B s init l r).1 ∧
    length (tree loc fixed ink start init δ E h) x y≤(b+1)*(run (segment δ h true B) (segment δ h false B) B s init l r).2+2 at actual
  have runEq:run (segment δ h true B) (segment δ h false B) B s init l r=((E g).answer,(E g).crossings h):=by
    cases e:s with
    | false=>
      have e':side h start=false:=e
      have z:=operational δ h (E g) B B B bound bound bound false e r l
        (by simp [r,rightMem,e',config])
        (by simp [l,leftMem,e']) R L
      have ph:=phases δ h B B false init r l
      simpa only [Bool.false_eq_true,if_false] using ph.symm.trans z
    | true=>
      have e':side h start=true:=e
      have z:=operational δ h (E g) B B B bound bound bound true e l r
        (by simp [l,leftMem,e',config])
        (by simp [r,rightMem,e']) L R
      have ph:=phases δ h B B true init l r
      simpa only [if_true] using ph.symm.trans z
  rw [runEq] at actual;exact actual

theorem positive_cost (h:ℤ) (correct:∀g,(E g).answer=true↔contains g) (large:4096≤n+1)
    (lo:(1:ℚ)/3≤MainAverage.mean (colorWeight (colour loc h))) (hi:MainAverage.mean (colorWeight (colour loc h))≤2/3):
    (n+1:ℕ)/26≤(b+1:ℕ)*MainAverage.mean (fun p:TourSampling.Cycle n=>((E (adjacency p)).crossings h:ℚ))+2:=by
  letI : Nonempty (TourSampling.Cycle n):=⟨TourSampling.sampled 1⟩
  let C:=colour loc h
  let T:=tree loc fixed ink start init δ E h
  have ok(p q:TourSampling.Cycle n):T.eval (localData C true p) (localData C false q)=true ↔ Accept (localData C true p) (localData C false q):=by
    rw [(faithful loc fixed ink start init δ E h _ _).1,correct,mixed_accepts]
  have bound:=PositiveProtocol.expectation C T ok large lo hi
  have each(p:TourSampling.Cycle n):(time C T p:ℚ)≤(b+1:ℕ)*((E (adjacency p)).crossings h:ℚ)+2:=by
    have f:=(faithful loc fixed ink start init δ E h (localData C true p) (localData C false p)).2
    change time C T p≤(b+1)*(E (merge C (localData C true p) (localData C false p))).crossings h+2 at f
    rw [same] at f;exact_mod_cast f
  have z:=bound.trans (MainAverage.mean_mono each)
  rwa [MainAverage.mean_add,AnalysisSplit.mean_scale,MainAverage.mean_const] at z

#print axioms owns
#print axioms mixed_accepts
#print axioms faithful
#print axioms positive_cost
end Paper7.TapeInput
