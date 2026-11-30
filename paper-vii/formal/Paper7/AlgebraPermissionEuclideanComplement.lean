import Paper7.AlgebraPermissionEuclideanSweep
import Paper7.NativeBinarySubtractTemplate

/-! Compute the canonical residue of the negative of an unsigned
remainder. The zero residue and the divisor itself are both handled
by the same physical subtraction and restoring division. -/
namespace Paper7.PermissionEuclideanComplement
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def temp (w base:Term k):=base.plus ((Term.constant 2).times w)
def difference (w base:Term k):=base.plus w
def next_ (w base:Term k):=(temp w base).plus (.constant 4)
def output (w base:Term k):=PermissionEuclideanSweep.output w (next_ w base)
def family (w r b base:Term k):Family k:=.seq (subTemplate w b r base (temp w base))
  (PermissionDivisionPrinter.emitter w (difference w base) b (next_ w base))
theorem computed (w r b base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (pos:0<y) (xy:x≤y) (yw:y<2^(w.eval v)) (rf:r.eval v+w.eval v≤base.eval v) (bf:b.eval v+w.eval v≤base.eval v)
    (rv:view m (r.eval v) (w.eval v)=BitStream.low (w.eval v) x [])
    (bv:view m (b.eval v) (w.eval v)=BitStream.low (w.eval v) y []):
    let t:=rows 0 m ((family w r b base).rows v)
    (∀i:ℕ,i<base.eval v → t i=m i) ∧ view t ((output w base).eval v) (w.eval v)=BitStream.low (w.eval v) ((y-x)%y) []:=by
  let W:=w.eval v;let d:=base.eval v;let B:=b.eval v;let R:=r.eval v;let s:=(temp w base).eval v
  let t:=rows 0 m (subRows W B R d s)
  have se:s=d+2*W:=by change d+((Term.constant 2).times w).eval v=_;rw [Term.times_value];rfl
  have nx:(next_ w base).eval v=s+4:=rfl
  have lo:d≤(next_ w base).eval v:=by rw [nx,se];omega
  have old (i:ℕ) (hi:i<d):t i=m i:=sub_old _ _ _ d s m bf (by rw [se]) i hi
  have diff:=word_sub W B R d s m (y:Word W) (x:Word W) bf rf (by rw [se])
    (bv.trans (encode_cast W y).symm) (rv.trans (encode_cast W x).symm)
  rw [←Nat.cast_sub xy,encode_cast] at diff
  have run:=PermissionEuclideanSweep.computed w (difference w base) b (next_ w base) v t (y-x) y pos
    ((Nat.sub_le y x).trans_lt yw) yw (by change d+W+W≤_;rw [nx,se];omega) (bf.trans lo)
    diff ((below_view m t d B W old bf).trans bv)
  dsimp only;simp only [family,Family.rows,sub_template,rows_append]
  exact ⟨fun i hi=>(run.1 i (hi.trans_le lo)).trans (old i hi),run.2⟩

theorem later (w base:Term k) (v:Fin k→ℕ):base.eval v≤(output w base).eval v:=by
  apply le_trans _ (PermissionEuclideanSweep.later w (next_ w base) v)
  change base.eval v≤base.eval v+((Term.constant 2).times w).eval v+4;omega

#print axioms computed
end Paper7.PermissionEuclideanComplement
