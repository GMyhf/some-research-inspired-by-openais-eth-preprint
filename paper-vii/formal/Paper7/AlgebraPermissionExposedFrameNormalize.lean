import Paper7.AlgebraPermissionExposedFrameBytes
import Paper7.AlgebraPermissionExposedPositiveReply
import Paper7.NativeBinaryCopy

/-! One fixed source loop widens a genuinely framed raw reply by its
own last bit, computes the original incidence parity by a bounded
scan, negates when required, and writes the normalized target word. -/
namespace Paper7.PermissionExposedFrameNormalize
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation PermissionExposedReplyFrame PermissionExposedPackingFormula

def signed (h:ℕ) (z:ℤ):ℤ:=if h%2=0 then z else -z
theorem magnitude (h:ℕ) (z:ℤ):(signed h z).natAbs=z.natAbs:=by unfold signed;split <;> simp
theorem cast_ (h w:ℕ) (z:ℤ):(signed h z:Word w)=(-1:Word w)^h*(z:Word w):=by
  rw [PermissionExposedPositiveReply.power];unfold signed;split <;> simp

def widen (a S w tmp:Term d):Family d:=
  ResidueSlices.paint w tmp (read a.up S.up (ResidueSlices.index d))
theorem widened (a S w tmp:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (k:ℕ) (z:ℤ)
    (size:z.natAbs<2^k) (cap:k+1≤S.eval v) (room:a.eval v+2*(S.eval v+1)≤tmp.eval v)
    (frame:Seen (a.eval v) (S.eval v) k (z:Word (k+1)) m):
    let out:=rows 0 m ((widen a S w tmp).rows v)
    view out (tmp.eval v) (w.eval v)=encode (w.eval v) (z:Word (w.eval v)) ∧ agree (tmp.eval v) out m:=by
  have bit (i:ℕ) (hi:i<w.eval v):(read a.up S.up (ResidueSlices.index d)).Yields (extend v i) m (tmp.eval v)
      ((z:Word (w.eval v)).val.testBit i):=by
    have r:=read_bit a.up S.up (ResidueSlices.index d) (extend v i) m k (z:Word (k+1)) (tmp.eval v)
      (by rwa [Term.lifted]) (by rwa [Term.lifted,Term.lifted]) (by rwa [Term.lifted,Term.lifted])
    rw [PermissionExposedSignedDigits.extension z k _ i size hi]
    simpa only [ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] using r
  obtain ⟨bits,save⟩:=ResidueSlices.painted w tmp (read a.up S.up (ResidueSlices.index d)) v m (fun i hi=>(bit i hi).1)
  refine ⟨?_,save⟩
  apply (low_at ..).mpr;intro i;exact (bits i).trans (bit i i.isLt).2

def evenF (h:Term d):Formula d:=let i:=ResidueSlices.index d
  .any (h.plus (.constant 1)) (eqF (i.plus i) h.up)
def negativeF (h:Term d):Formula d:=Formula.same false (evenF h)
theorem parity (h:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ):
    (negativeF h).Yields v m dst (decide (h.eval v%2≠0)):=by
  have even_:=any_ (h.plus (.constant 1)) _ v m dst (fun i=>i+i=h.eval v) (by
    intro i _;apply equal (eq_checked ((ResidueSlices.index d).plus (ResidueSlices.index d)) h.up (extend v i) m dst)
    simp only [Term.plus,Term.eval,Bin.eval,ResidueSlices.index,Term.lifted,extend,Fin.lastCases_last])
  have iff_:(∃j<(h.plus (.constant 1)).eval v,j+j=h.eval v) ↔ h.eval v%2=0:=by
    change (∃j<h.eval v+1,j+j=h.eval v) ↔ _
    constructor
    · rintro ⟨j,_,eq⟩;omega
    · intro e;exact ⟨h.eval v/2,by omega,by omega⟩
  have sign:=negative _ (equal even_ iff_)
  exact ⟨sign.1,Bool.eq_iff_iff.mpr (sign.2.trans (by simp only [decide_eq_true_eq]))⟩

def output (w tmp:Term d):=tmp.plus w
def work (w tmp:Term d):=(output w tmp).plus (.constant 1)
def family (h a S w dst tmp:Term d):Family d:=
  let flag:=output w tmp;let next_:=work w tmp
  .seq (widen a S w tmp) (.seq ((negativeF h).source flag) (.seq (PermissionGaussianNegate.emit w tmp flag next_)
    (copyTemplate w (PermissionGaussianNegate.oT w next_) dst)))

theorem normalized (h a S w dst tmp:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (k:ℕ) (z:ℤ)
    (size:z.natAbs<2^k) (cap:k+1≤S.eval v) (room:a.eval v+2*(S.eval v+1)≤tmp.eval v)
    (free:dst.eval v+w.eval v≤tmp.eval v)
    (frame:Seen (a.eval v) (S.eval v) k (signed (h.eval v) z:Word (k+1)) m):
    let out:=rows 0 m ((family h a S w dst tmp).rows v)
    view out (dst.eval v) (w.eval v)=encode (w.eval v) (z:Word (w.eval v)) ∧
      (∀i : ℕ, i < tmp.eval v → (i < dst.eval v ∨ dst.eval v + w.eval v ≤ i) → out i = m i):=by
  let t:=tmp.eval v;let n:=w.eval v;let flag:=output w tmp;let next_:=work w tmp;let b:=dst.eval v
  let s:=rows 0 m ((widen a S w tmp).rows v);let u:=rows 0 s (((negativeF h).source flag).rows v)
  let x:Word n:=signed (h.eval v) z
  have wide:=widened a S w tmp v m k (signed (h.eval v) z) (by rwa [magnitude]) cap room frame
  have ev:=parity h v s (flag.eval v)
  have f:=ResidueVerdict.formula (flag.eval v) (negativeF h) flag v s ev.1 le_rfl s (fun _ _=>rfl)
  have flag_:u (flag.eval v)=decide (h.eval v%2≠0):=f.1.trans ev.2
  have keep:agree (flag.eval v) u s:=f.2
  have fa:flag.eval v=t+n:=rfl
  have nx:next_.eval v=t+n+1:=rfl
  have in_:view u t n=encode n x:=(below_view s u _ t n keep (by rw [fa])).trans wide.1
  let R:=rows 0 u (PermissionGaussianNegate.code_ n t (flag.eval v) (next_.eval v))
  have nv:=PermissionGaussianNegate.word n t (flag.eval v) (next_.eval v) u x (by rw [nx];omega) (by rw [fa,nx];omega) in_
  have val:(if u (flag.eval v) then -x else x)=(z:Word n):=by
    rw [flag_];dsimp only [x,signed];by_cases even_:h.eval v%2=0 <;> simp [even_]
  rw [val] at nv
  have oc:(PermissionGaussianNegate.oT w next_).eval v=PermissionGaussianNegate.out n (next_.eval v):=by
    simp only [PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,Term.plus,Term.times_value,Term.eval,Bin.eval,
      PermissionGaussianNegate.out,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch,n]
  have late:t≤PermissionGaussianNegate.out n (next_.eval v):=by
    rw [nx];unfold PermissionGaussianNegate.out PermissionGaussianNegate.mux PermissionGaussianNegate.scratch;omega
  dsimp only;simp only [family,Family.rows,rows_append,PermissionGaussianNegate.printed,copy_template]
  change view (rows 0 R (copyRows n ((PermissionGaussianNegate.oT w next_).eval v) b)) b n=_ ∧ _
  rw [oc]
  refine ⟨(copy_value n _ b R (Or.inr (free.trans late))).trans nv,?_⟩
  intro i hi area
  exact (copy_other _ _ _ _ R area).trans
    ((PermissionGaussianNegate.before _ _ _ _ _ i (by rw [nx];omega)).trans
      ((keep i (by rw [fa];omega)).trans (wide.2 i hi)))

#print axioms widened
#print axioms normalized
end Paper7.PermissionExposedFrameNormalize
