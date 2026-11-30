import Paper7.DegreeThreeCrossOriginal
import Paper7.DegreeThreePlaneStraight

/-! Numerical descriptions for local drawings. Every actual vertex and
named edge is injected into its physical slot; retained edges keep
their old slots, including when a neighboring edge is removed. Geometry
checked on all enabled numerical slots consequently applies to the real
mathematical graph. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
open scoped Classical
structure Code (L:Type) where
  n:ℕ
  m:ℕ
  src:ℕ→ℕ
  dst:ℕ→ℕ
  active:ℕ→Bool
  mark:L→ℕ

structure View {L:Type} (W:Wired L) (C:Code L) where
  v:W.V→ℕ
  e:W.E→ℕ
  v_inj:Function.Injective v
  e_inj:Function.Injective e
  v_lt:∀x,v x<C.n
  e_lt:∀x,e x<C.m
  live:∀x,C.active (e x)=true
  src:∀x,C.src (e x)=v (W.G.src x)
  dst:∀x,C.dst (e x)=v (W.G.dst x)
  mark:∀l,C.mark l=e (W.signal l)

def appended {A:Type} {k:ℕ} (n:ℕ) (old:A→ℕ):A⊕Fin k→ℕ:=Sum.elim old (fun j=>n+j.val)
theorem bounded {A:Type} {k:ℕ} {n:ℕ} {f:A→ℕ} (cap:∀a,f a<n) (j:A⊕Fin k):
    appended n f j<n+k:=by
  rcases j with a|j
  · exact (cap a).trans_le (Nat.le_add_right ..)
  · exact Nat.add_lt_add_left j.isLt _
theorem injective {A:Type} {k:ℕ} {n:ℕ} {f:A→ℕ} (h:Function.Injective f) (cap:∀a,f a<n):
    Function.Injective (@appended A k n f):=by
  rintro (a|i) (b|j) eq
  · exact congrArg Sum.inl (h eq)
  · change f a=n+j.val at eq;have:=cap a;omega
  · change n+i.val=f b at eq;have:=cap b;omega
  · change n+i.val=n+j.val at eq;exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel eq))

def extend {k:ℕ} (old:ℕ→ℕ) (n:ℕ) (fresh:Fin k→ℕ) (v:ℕ):ℕ:=
  if v<n then old v else if h:v-n<k then fresh ⟨v-n,h⟩ else 0
theorem extend_old {k:ℕ} (old:ℕ→ℕ) (n:ℕ) (fresh:Fin k→ℕ) (v:ℕ) (lt_:v<n):
    extend old n fresh v=old v:=by rw [extend,if_pos lt_]
theorem extend_new {k:ℕ} (old:ℕ→ℕ) (n:ℕ) (fresh:Fin k→ℕ) (j:Fin k):
    extend old n fresh (n+j.val)=fresh j:=by
  simp only [extend,Nat.not_lt_of_ge (Nat.le_add_right n j.val),if_false,Nat.add_sub_cancel_left,dif_pos j.isLt]

def All {L:Type} (W:Wired L):Wired W.E:=⟨W.V,W.E,W.vertexType,W.edgeType,W.G,Function.Embedding.refl _⟩
def allCode {L:Type} {W:Wired L} {C:Code L} (R:View W C):Code W.E:=⟨C.n,C.m,C.src,C.dst,C.active,R.e⟩
def allView {L:Type} {W:Wired L} {C:Code L} (R:View W C):View (All W) (allCode R):=
  ⟨R.v,R.e,R.v_inj,R.e_inj,R.v_lt,R.e_lt,R.live,R.src,R.dst,fun _=>rfl⟩

variable {L:Type} {W:Wired L} {C:Code L}
def placed (R:View W C) (point:ℕ→Point):W.V→Point:=point∘R.v

def checkedStraight (R:View W C) (p:ℕ→Point)
    (unique_:∀i<C.n,∀j<C.n,p i=p j→i=j)
    (dist:∀i<C.m,C.active i=true→C.src i≠C.dst i)
    (clear:∀i<C.m,C.active i=true→∀v<C.n,boxed (p (C.src i)) (p (C.dst i)) (p v)→v=C.src i ∨ v=C.dst i)
    (safe:∀i<C.m,∀j<C.m,C.active i=true→C.active j=true→i≠j→
      let a:=C.src i;let b:=C.dst i;let c:=C.src j;let d:=C.dst j
      apart (p a) (p b) (p c) (p d) ∨
      ((a=c ∨ a=d) ∧ pin (p a) (p b) (p c) (p d) (p a)) ∨
      ((b=c ∨ b=d) ∧ pin (p a) (p b) (p c) (p d) (p b))):Drawing W.G:=by
  apply straight W.G (placed R p)
  · exact fun x y h=>R.v_inj (unique_ _ (R.v_lt x) _ (R.v_lt y) h)
  · intro e eq;have h:=dist _ (R.e_lt e) (R.live e);rw [R.src,R.dst,eq] at h;exact h rfl
  · intro e v hx
    obtain h|h:=clear _ (R.e_lt e) (R.live e) _ (R.v_lt v) (by rw [R.src,R.dst];exact hx)
    · exact .inl (R.v_inj (h.trans (R.src _)))
    · exact .inr (R.v_inj (h.trans (R.dst _)))
  · intro e f ne
    have h:=safe _ (R.e_lt e) _ (R.e_lt f) (R.live e) (R.live f) (fun same=>ne (R.e_inj same))
    dsimp only at h
    simp only [R.src,R.dst] at h
    rcases h with space|⟨touch,bounds⟩|⟨touch,bounds⟩
    · exact .inl space
    · exact .inr (.inl ⟨touch.imp (fun eq=>R.v_inj eq) (fun eq=>R.v_inj eq),bounds⟩)
    · exact .inr (.inr ⟨touch.imp (fun eq=>R.v_inj eq) (fun eq=>R.v_inj eq),bounds⟩)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.checkedStraight
