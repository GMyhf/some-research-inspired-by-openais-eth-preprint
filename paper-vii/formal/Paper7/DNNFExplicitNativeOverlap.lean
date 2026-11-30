import Paper7.FinitePrecisionTwoMenus

/-! A single allocation of actual old two-ended occurrences supplies
both class budgets. Each assigned four-slot segment of a class is an
injective witness for its load. Its quarter-class capacity leaves room
for the odd correction in the hiding half of the very same host. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open SourceSeats SourceFilling SourceHost ExposureSeats
variable {E V:Type} [Fintype E] {k r b:ℕ} (o:E×Bool→V)
  (left:V→Word (k+2) r) (right:E→Word (k+2) r)
  (slots:E×Bool↪Segment k r b)
  (loc:∀e,cell (seat (slots e) 0)=originalClass o left right e)

include loc in
theorem assigned_load (u v:Word (k+2) r):oldLoad o left right u v≤b*4*2^k:=by
  let T:={e:E×Bool // (left ∘ o) e=u ∧ (right ∘ Prod.fst) e=v}
  let S:={w:Segment k r b // cell (seat w 0)=(u,v)}
  let f:T→S:=fun e=>⟨slots e.val,(loc e.val).trans (Prod.ext e.property.1 e.property.2)⟩
  have inject:Function.Injective f:=by
    intro a b h;exact Subtype.ext (slots.injective (congrArg Subtype.val h))
  exact (Fintype.card_le_of_injective f inject).trans_eq (segment_card (u,v))

theorem adjusted (n:ℕ):adjust n≤2*n:=by
  rcases n with _|n
  · simp [adjust]
  · unfold adjust;split <;>omega

theorem half_room {h:ℕ} (s:E×Bool↪Segment k r (2*h))
    (labels:∀e,cell (seat (s e) 0)=originalClass o left right e) (u v:Word (k+2) r):
    adjust (oldLoad o left right u v)≤height (k+2) h:=by
  have le:=assigned_load o left right s labels u v
  have scale:2*(2*h*4*2^k)=height (k+2) h:=by unfold height;rw [pow_add];ring
  exact (adjusted _).trans ((Nat.mul_le_mul_left 2 le).trans_eq scale)

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.half_room
