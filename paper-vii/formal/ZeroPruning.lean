import LiveOccurrence

/-! A typed fixed-trace calculus. The width index on an actual quotient is
b+w -> w; its universal proof of exact divisibility is stored with the
gate, as in the native fixed-phase receiver. -/
namespace CP131.PeakTrace.ZeroPruning

structure WordSystem where
  Word : Nat → Type
  zero : ∀ w, Word w
  Legal : ∀ {w b}, Word (b+w) → Prop
  shift : ∀ {w b} (x : Word (b+w)), Legal (w:=w) (b:=b) x → Word w
  shift_zero : ∀ w b (ok : Legal (w:=w) (b:=b) (zero (b+w))),
    shift (zero (b+w)) ok = zero w

variable (S : WordSystem) {X : Type}

inductive Expr : Nat → (w : Nat) → (X → S.Word w) → Type
  | atom (d w : Nat) (v : X → S.Word w) : Expr d w v
  | constZero (d w : Nat) (f : X → S.Word w) : (∀ i, f i = S.zero w) → Expr d w f
  | unary {d w v f} (op : S.Word w → S.Word v) : Expr d w f → Expr d v (fun x => op (f x))
  | binary {d w f g} (op : S.Word w → S.Word w → S.Word w) :
      Expr d w f → Expr d w g → Expr d w (fun x => op (f x) (g x))
  | carry {d w f} : Expr d w f → Expr (d+1) w f
  | quotient {d w} (tag b : Nat) {f : X → S.Word (b+w)} :
      Expr d (b+w) f → (h : ∀ x, S.Legal (w:=w) (b:=b) (f x)) →
      Expr (d+1) w (fun x => S.shift (f x) (h x))

structure Event where
  tag : Nat
  exponent : Nat
  deriving DecidableEq

namespace Expr
variable {S : WordSystem} {d w : Nat} {f : X → S.Word w}

def events : {d w : Nat} → {f : X → S.Word w} → Expr S d w f → List Event
  | _,_,_, .atom .. | _,_,_, .constZero .. => []
  | _,_,_, .unary _ x | _,_,_, .carry x => events x
  | _,_,_, .binary _ x y => events x ++ events y
  | _,_,_, .quotient tag b x _ => ⟨tag,b⟩ :: events x

def length : {d w : Nat} → {f : X → S.Word w} → Expr S d w f → Nat
  | _,_,_, .atom .. | _,_,_, .constZero .. => 1
  | _,_,_, .unary _ x | _,_,_, .carry x | _,_,_, .quotient _ _ x _ => length x + 1
  | _,_,_, .binary _ x y => length x + length y + 1

def Witness (e : Event) : {d w : Nat} → {f : X → S.Word w} → Expr S d w f → Prop
  | _,_,_, .atom .. | _,_,_, .constZero .. => False
  | _,_,_, .unary _ x | _,_,_, .carry x => Witness e x
  | _,_,_, .binary _ x y => Witness e x ∨ Witness e y
  | _,_,_, @quotient _ _ _ w tag b v x h => (e = ⟨tag,b⟩ ∧
      ∃ input, v input ≠ S.zero (b+w) ∧ S.shift (v input) (h input) ≠ S.zero w) ∨ Witness e x

theorem prune (p : Expr S d w f) :
    ∃ q : Expr S d w f, q.length ≤ p.length ∧
      (∀ e ∈ q.events, e ∈ p.events ∧ q.Witness e ∧ p.Witness e) := by
  classical
  induction p with
  | atom d w f => exact ⟨.atom d w f, Nat.le_refl _, by simp [events]⟩
  | constZero d w f h => exact ⟨.constZero d w f h, Nat.le_refl _, by simp [events]⟩
  | unary op x ih =>
    obtain ⟨y,hl,hw⟩ := ih
    exact ⟨.unary op y, Nat.succ_le_succ hl, hw⟩
  | carry x ih =>
    obtain ⟨y,hl,hw⟩ := ih
    exact ⟨.carry y, Nat.succ_le_succ hl, hw⟩
  | binary op x y ix iy =>
    obtain ⟨v,vlen,vw⟩ := ix
    obtain ⟨z,zlen,zw⟩ := iy
    refine ⟨.binary op v z, Nat.succ_le_succ (Nat.add_le_add vlen zlen), ?_⟩
    intro e he
    rcases List.mem_append.mp he with left | right
    · obtain ⟨a,b,c⟩ := vw e left
      exact ⟨List.mem_append_left _ a, Or.inl b, Or.inl c⟩
    · obtain ⟨a,b,c⟩ := zw e right
      exact ⟨List.mem_append_right _ a, Or.inr b, Or.inr c⟩
  | @quotient d w tag b v x h ih =>
    by_cases live : ∃ input, S.shift (v input) (h input) ≠ S.zero w
    · obtain ⟨y,hl,hw⟩ := ih
      refine ⟨.quotient tag b y h, Nat.succ_le_succ hl, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with same | rest
      · obtain ⟨input,nz⟩ := live
        have n_input : v input ≠ S.zero (b+w) := by
          intro zero
          apply nz
          have H (a : S.Word (b+w)) (ok : S.Legal (w:=w) (b:=b) a)
              (az : a = S.zero (b+w)) : S.shift a ok = S.zero w := by
            subst a
            exact S.shift_zero w b ok
          exact H (v input) (h input) zero
        exact ⟨List.mem_cons.mpr (.inl same), Or.inl ⟨same, input,n_input,nz⟩,
          Or.inl ⟨same,input,n_input,nz⟩⟩
      · obtain ⟨a,c,e'⟩ := hw e rest
        exact ⟨List.mem_cons_of_mem _ a, Or.inr c, Or.inr e'⟩
    · have eq (input : X) : S.shift (v input) (h input) = S.zero w := by
        apply Classical.byContradiction
        intro nz
        exact live ⟨input,nz⟩
      exact ⟨.constZero (d+1) w _ eq, Nat.succ_le_succ (Nat.zero_le _), by simp [events]⟩

/-- The typed witness is attached to the original expression (its gate
tag remains the same), not merely to a new cap or to an unrelated run. -/
theorem pruned_family_peak {J : Type} (S : WordSystem) (all : List J)
    (depth width : J → Nat) (val : ∀ j, X → S.Word (width j))
    (original : ∀ j, Expr S (depth j) (width j) (val j))
    (T : Nat) (pos : 0<T)
    (capacity :
      ∀ q : ∀ j, Expr S (depth j) (width j) (val j),
        (∀ j, (q j).length ≤ (original j).length) →
        ∃ j : J, ∃ a ∈ List.replicate (depth j)
          (indexedPeak all (fun j => (q j).events.map Event.exponent)), 2^T≤a+1) :
    ∃ j ∈ all, ∃ e ∈ (original j).events,
      (original j).Witness e ∧ 2^T≤e.exponent+1 := by
  let q := fun j => (prune (original j)).choose
  have h (j : J) := (prune (original j)).choose_spec
  obtain ⟨j,hj,exp,he,size⟩ := indexed_actual all _ depth T pos (capacity q (fun j => (h j).1))
  obtain ⟨e,hit,rfl⟩ := List.mem_map.mp he
  obtain ⟨inOld,_,witness⟩ := (h j).2 e hit
  exact ⟨j,hj,e,inOld,witness,size⟩

end Expr
end CP131.PeakTrace.ZeroPruning
#print axioms CP131.PeakTrace.ZeroPruning.Expr.prune

#print axioms CP131.PeakTrace.ZeroPruning.Expr.pruned_family_peak
