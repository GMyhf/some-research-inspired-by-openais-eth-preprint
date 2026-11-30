import Paper7.FinitePrecisionExposingLabels

/-! Reserve the two low owner symbols only. The original published
collision bound on the remaining labels supplies the physical reserve
capacity for every ordered full-word class. -/

namespace Paper7.ExposureSeats

open SourceSeats SourceFilling Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {k r b:ℕ} {V E:Type} [Fintype V] [Fintype E]

def prepend (g h:Fin r) (w:Word k r) : Word (k+2) r := Fin.cases g (Fin.cases h w)
def strip (w:Word (k+2) r) : Word k r := fun i=>w i.succ.succ

@[simp] theorem strip_prepend (g h:Fin r) (w:Word k r) : strip (prepend g h w)=w := by funext i;rfl

theorem fixed_core (g h:Fin r) (l c:Word k r) : Core (prepend g h l,prepend g h c) := by
  intro i;refine Fin.cases (fun _=>rfl) (fun j=>?_) i
  refine Fin.cases (fun _=>rfl) (fun t ht=>False.elim ?_) j
  change t.val+1+1<2 at ht;omega

variable (own:E×Bool→V) (g h:Fin r) (l:V→Word k r) (c:E→Word k r)

omit [Fintype V] in
theorem shortened (z:Cell (k+2) r) :
    Fintype.card (Fibre (originalClass own (prepend g h ∘ l) (prepend g h ∘ c)) z)≤
      SourceHost.oldLoad own l c (strip z.1) (strip z.2) := by
  let f : Fibre (originalClass own (prepend g h ∘ l) (prepend g h ∘ c)) z→
      {e:E×Bool // (l ∘ own) e=strip z.1 ∧ (c ∘ Prod.fst) e=strip z.2} := fun e=>⟨e.val,by
        have hl:=congrArg (fun u:Cell (k+2) r=>strip u.1) e.property
        have hc:=congrArg (fun u:Cell (k+2) r=>strip u.2) e.property
        exact ⟨hl,hc⟩⟩
  apply Fintype.card_le_of_injective f
  intro x y eq;apply Subtype.ext;exact congrArg (fun q:{e:E×Bool // (l ∘ own) e=strip z.1 ∧ (c ∘ Prod.fst) e=strip z.2}=>q.val) eq

theorem load_quarter {M D H Δ x:ℕ} (hm:((x:ℚ)-M/D)^2≤2*M*Δ) (hμ:(M:ℚ)/D≤H/8)
    (hv:(2:ℚ)*M*Δ≤((H:ℚ)/8)^2) : 4*x≤H := by
  have diff:(x:ℚ)-M/D≤H/8:=by
    by_contra! e
    have pos:(0:ℚ)≤H/8:=by positivity
    nlinarith only [hm,hv,mul_pos (sub_pos.mpr e) (show 0<(x:ℚ)-M/D+H/8 by linarith)]
  exact_mod_cast (show (4:ℚ)*x≤H by linarith)

variable [DecidableEq E] [DecidableEq V] [Inhabited (Fin r)]

include h in
/-- A squared variance and density condition in the public size
parameters only, independent of the actual word labels and of T. -/
theorem public_allocation (Δ:ℕ) (hl:∀v,Fintype.card {e:E×Bool // own e=v}≤Δ) (hc:2≤Δ)
    (density:(Fintype.card (E×Bool):ℚ)/Fintype.card (MainLayout.Label (Fin k) (Fin r))≤(b*4*2^(k+2):ℕ)/8)
    (variance:(2:ℚ)*Fintype.card (E×Bool)*Δ≤(((b*4*2^(k+2):ℕ):ℚ)/8)^2) :
    ∃l:V→Word (k+2) r,∃c:E→Word (k+2) r,∃slots:E×Bool ↪ Segment k r b,
      (∀v,l v 0=g) ∧ (∀e,Core (cell (seat (slots e) 0))) ∧
      ∀e,cell (seat (slots e) 0)=originalClass own l c e := by
  classical
  have cols (e:E) : Fintype.card {q:E×Bool // q.1=e}≤Δ:=by
    let eq : {q:E×Bool // q.1=e}≃Bool := {
      toFun :=fun q=>q.val.2
      invFun :=fun s=>⟨(e,s),rfl⟩
      left_inv :=fun q=>Subtype.ext (Prod.ext q.property.symm rfl)
      right_inv :=fun _=>rfl }
    rw [Fintype.card_congr eq,Fintype.card_bool];exact hc
  obtain ⟨l,c,coll⟩:=SourceLabels.choose_labels (T:=Fin k) (A:=Fin r) own Prod.fst Δ hl cols
  let f:=originalClass own (prepend g h ∘ l) (prepend g h ∘ c)
  have room (z) : Fintype.card (Fibre f z)≤b*4*2^k:=by
    have side:=shortened own g h l c z
    have hh:=load_quarter (coll (strip z.1) (strip z.2)) density variance
    change 4*SourceHost.oldLoad own l c (strip z.1) (strip z.2)≤b*4*2^(k+2) at hh
    rw [pow_add,show 2^2=4 by decide,←Nat.mul_assoc] at hh
    change Fintype.card (Fibre (originalClass own (prepend g h ∘ l) (prepend g h ∘ c)) z)≤_
    omega
  refine ⟨prepend g h ∘ l,prepend g h ∘ c,reserve f room,fun _=>rfl,?_,reserved_cell f room⟩
  intro e;rw [reserved_cell];exact fixed_core g h _ _

#print axioms public_allocation

end Paper7.ExposureSeats
