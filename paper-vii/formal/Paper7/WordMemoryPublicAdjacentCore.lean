import Paper7.WordMemoryPublicAdjacentRelabel
import Paper7.WordMemoryPublicStaticBlock

/-! Removing timestamp wires leaves the original adjacent test unchanged.
The same two fixed finite blocks suffice at all public clock widths. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent

def bridge (b B k : ℕ) (j : Fin (PackedLog.width b B 0)):Fin (PackedLog.width b B k):=
  ⟨if j.val ≤ B then j.val else j.val+k,by
    have h:=j.isLt;unfold PackedLog.width at *;split <;>omega⟩
def localRow (r : Row I b B k):Row I b B 0:=r ∘ bridge b B k

theorem local_data (r : Row I b B k):data (localRow r)=data r:=by
  funext j;apply congrArg r;apply Fin.ext
  simp [bridge,show j.val ≤ B from j.isLt.le]

theorem local_addr (r : Row I b B k):addr (localRow r)=addr r:=by
  funext j;apply congrArg r;apply Fin.ext
  change (if B+1+0+j.val ≤ B then B+1+0+j.val else B+1+0+j.val+k)=B+1+k+j.val
  rw [if_neg (by omega)];omega

theorem local_flag (r : Row I b B k):flag (localRow r)=flag r:=by
  apply congrArg r;apply Fin.ext
  simp [bridge]

theorem strip_one (r : Row I b B k) (prev : Option (Row I b B k)):
    one (localRow r) (prev.map localRow)=one r prev:=by
  cases prev <;>simp [one,local_flag,local_addr,local_data]

abbrev Pair (b B : ℕ):=Bool × Fin (PackedLog.width b B 0)
def first (b B : ℕ):Block (Pair b B) Unit:=
  one (t:=0) (Prod.mk true) (none:Option (Row (Pair b B) b B 0))
def later (b B : ℕ):Block (Pair b B) Unit:=
  one (t:=0) (Prod.mk true) (some (Prod.mk false):Option (Row (Pair b B) b B 0))
def route (r prev : Row I b B k) (j : Pair b B):I:=
  if j.1 then localRow r j.2 else localRow prev j.2

theorem first_original (r : Row I b B k):relabel (first b B) (route r r)=one r none:=by
  rw [first,relabel_one]
  exact strip_one r none

theorem later_original (r prev : Row I b B k):relabel (later b B) (route r prev)=one r (some prev):=by
  rw [later,relabel_one]
  exact strip_one r (some prev)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent.later_original
