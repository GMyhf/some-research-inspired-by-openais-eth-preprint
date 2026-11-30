import Paper7.NativeGraphSampleIndex
import Paper7.NativeGraphChoiceRounds

/-! Resolve a partially assigned vertex word from the actual earlier
winner rows, the current trial word, or one of the four independent
completion counters. Every tape read uses the public physical
stride and the true workspace frontier. -/
namespace Paper7.NativeGraphTrial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionBarePhysicalField

def vertex (start stride offset id label:ℕ):ℕ:=start+stride*id+offset+label
def vertexT (start stride offset id value:Term k):Term k:=((start.plus (stride.times id)).plus offset).plus value
theorem located (start stride offset id value:Term k) (v:Fin k→ℕ):
    (vertexT start stride offset id value).eval v=vertex (start.eval v) (stride.eval v) (offset.eval v) (id.eval v) (value.eval v):=by
  simp only [vertexT,vertex,Term.plus,Term.times_value,Term.eval,Bin.eval]

def resolved (history:ℕ→ℕ) (t c id fallback:ℕ):ℕ:=if id<t then history id else if id=t then c else fallback
def resolve (start stride offset t c id fallback value:Term k):Rel k:=
  .or (.and (.pure_ (less id t)) (.read (vertexT start stride offset id value)))
    (.or (.and (.pure_ (.eq id t)) (.pure_ (.eq c value)))
      (.and (.pure_ (less t id)) (.pure_ (.eq fallback value))))

def Past (m:ℤ→Bool) (cap start stride offset words t:ℕ) (history:ℕ→ℕ):Prop:=
  ∀j<t,∀w<words,vertex start stride offset j w<cap ∧ m (vertex start stride offset j w)=decide (history j=w)

theorem resolved_ (start stride offset t c id fallback value:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap words:ℕ) (history:ℕ→ℕ)
    (old:Past m cap (start.eval v) (stride.eval v) (offset.eval v) words (t.eval v) history)
    (valid:value.eval v<words):
    (resolve start stride offset t c id fallback value).holds v m cap ↔
      resolved history (t.eval v) (c.eval v) (id.eval v) (fallback.eval v)=value.eval v:=by
  simp only [resolve,Rel.holds,less_,Test.holds,located]
  rcases lt_trichotomy (id.eval v) (t.eval v) with lo|eq|hi
  · have h:=old _ lo _ valid
    rw [resolved,if_pos lo,h.2,decide_eq_true_eq];simp [lo,lo.ne,lo.not_gt,h.1]
  · rw [resolved,if_neg (by omega),if_pos eq,eq];simp
  · rw [resolved,if_neg hi.not_gt,if_neg hi.ne'];simp [hi,hi.not_gt,hi.ne']

def side (words start stride offset t c i j h z:Term k):Rel k:=
  .or (.pure_ (.eq i j)) (.ex words (.and
    (resolve start.up stride.up offset.up t.up c.up i.up h.up index)
    (resolve start.up stride.up offset.up t.up c.up j.up z.up index)))

theorem sided (words start stride offset t c i j h z:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (history:ℕ→ℕ)
    (old:Past m cap (start.eval v) (stride.eval v) (offset.eval v) (words.eval v) (t.eval v) history)
    (hr:∀u<t.eval v,history u<words.eval v) (cand:c.eval v<words.eval v) (first:h.eval v<words.eval v):
    (side words start stride offset t c i j h z).holds v m cap ↔
      i.eval v=j.eval v ∨ resolved history (t.eval v) (c.eval v) (i.eval v) (h.eval v)=resolved history (t.eval v) (c.eval v) (j.eval v) (z.eval v):=by
  let val:=fun (n f:Term k)=>resolved history (t.eval v) (c.eval v) (n.eval v) (f.eval v)
  have check (n f:Term k) (w:ℕ) (hw:w<words.eval v):
      (resolve start.up stride.up offset.up t.up c.up n.up f.up index).holds (extend v w) m cap ↔ val n f=w:=by
    apply (resolved_ _ _ _ _ _ _ _ _ _ _ _ (words.eval v) history (by simpa only [Term.lifted] using old) (by rwa [index_value])).trans
    simp only [val,Term.lifted,index_value]
  change (_∨∃r<words.eval v,_)↔_;apply or_congr_right
  constructor
  · rintro ⟨w,hw,a,b⟩;exact ((check i h w hw).mp a).trans ((check j z w hw).mp b).symm
  · intro e
    have bound:val i h<words.eval v:=by unfold val resolved;split <;>first | apply hr;assumption | split <;>assumption
    exact ⟨_,bound,(check i h _ bound).mpr rfl,(check j z _ bound).mpr e.symm⟩

end Paper7.NativeGraphTrial
#print axioms Paper7.NativeGraphTrial.sided
