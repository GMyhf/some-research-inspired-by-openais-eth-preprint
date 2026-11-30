import Paper7.NativeRadixEvaluate
import Paper7.NativeBinaryMux

namespace Paper7.NativePrimePairSelect
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def muxAt (p d:Term h):Term h:=d.plus p
def denominatorAt (p d:Term h):Term h:=d.plus ((Term.constant 3).times p)
def numeratorAt (p d:Term h):Term h:=d.plus ((Term.constant 4).times p)
def program (p a flag d:Term h):Family h:=
  .seq (NativeRadixEvaluate.powerWord (.constant 0) p d)
    (.seq (muxTemplate p a d flag (muxAt p d)) (maskTemplate p d flag (numeratorAt p d)))

theorem selected (p a flag d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (fit:a.eval v+p.eval v≤d.eval v) (fbit:flag.eval v<d.eval v)
    (raw:view m (a.eval v) (p.eval v)=BitStream.low (p.eval v) N []):
    let out:=rows 0 m ((program p a flag d).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧
      view out ((denominatorAt p d).eval v) (p.eval v)=
        BitStream.low (p.eval v) (if m (flag.eval v) then N else 1) [] ∧
      view out ((numeratorAt p d).eval v) (p.eval v)=
        BitStream.low (p.eval v) (if m (flag.eval v) then 1 else 0) []:=by
  have mv:(muxAt p d).eval v=d.eval v+p.eval v:=rfl
  have dv:(denominatorAt p d).eval v=d.eval v+3*p.eval v:=rfl
  have nv:(numeratorAt p d).eval v=d.eval v+4*p.eval v:=rfl
  let one:=rows 0 m ((NativeRadixEvaluate.powerWord (.constant 0) p d).rows v)
  let both:=rows 0 one (muxRows (p.eval v) (a.eval v) (d.eval v) (flag.eval v) ((muxAt p d).eval v))
  let out:=rows 0 both (maskRows (p.eval v) (d.eval v) (flag.eval v) ((numeratorAt p d).eval v))
  have one_:=NativeRadixEvaluate.power_written (Term.constant 0) p d v m
  change view one (d.eval v) (p.eval v)=BitStream.low (p.eval v) 1 [] ∧
    (∀i:ℕ,i<d.eval v → one i=m i) at one_
  have source:view one (a.eval v) (p.eval v)=BitStream.low (p.eval v) N []:=
    (below_view m one (d.eval v) _ _ one_.2 fit).trans raw
  have flag1:one (flag.eval v)=m (flag.eval v):=one_.2 _ fbit
  have both_old:∀i:ℕ,i<(muxAt p d).eval v → both i=one i:=by
    intro i hi
    exact mux_old _ _ _ _ _ one i hi
  have selected_:=mux_value (p.eval v) (a.eval v) (d.eval v) (flag.eval v) ((muxAt p d).eval v) one
    (by omega) (by rw [mv]) (by omega)
  have outAt:(muxAt p d).eval v+2*p.eval v=(denominatorAt p d).eval v:=by rw [mv,dv];omega
  rw [outAt,source,one_.1,flag1] at selected_
  have den:view both ((denominatorAt p d).eval v) (p.eval v)=
      BitStream.low (p.eval v) (if m (flag.eval v) then N else 1) []:=by
    change view both _ _=_
    cases bit:m (flag.eval v) <;> simpa only [bit,Bool.false_eq_true,↓reduceIte] using selected_
  have unit:view both (d.eval v) (p.eval v)=BitStream.low (p.eval v) 1 []:=
    (below_view one both ((muxAt p d).eval v) _ _ both_old (by rw [mv])).trans one_.1
  have flag2:both (flag.eval v)=m (flag.eval v):=(both_old _ (by omega)).trans flag1
  have out_old:∀i:ℕ,i<(numeratorAt p d).eval v → out i=both i:=by
    intro i hi
    exact map_old _ _ _ _ _ both i hi
  have num:view out ((numeratorAt p d).eval v) (p.eval v)=
      BitStream.low (p.eval v) (if m (flag.eval v) then 1 else 0) []:=by
    cases bit:m (flag.eval v) with
    | false=>
      simpa only [bit,Bool.false_eq_true,↓reduceIte] using
        mask_zero (p.eval v) (d.eval v) (flag.eval v) ((numeratorAt p d).eval v) both
          (by omega) (by omega) (flag2.trans bit)
    | true=>
      simpa only [bit,↓reduceIte] using
        (mask_copy (p.eval v) (d.eval v) (flag.eval v) ((numeratorAt p d).eval v) both
          (by omega) (by omega) (flag2.trans bit)).trans unit
  have retained:view out ((denominatorAt p d).eval v) (p.eval v)=
      BitStream.low (p.eval v) (if m (flag.eval v) then N else 1) []:=
    (below_view both out ((numeratorAt p d).eval v) _ _ out_old (by omega)).trans den
  simp only [program,Family.rows,rows_append,mux_template,mask_template]
  exact ⟨fun i hi=>(out_old i (by omega)).trans ((both_old i (by omega)).trans (one_.2 i hi)),retained,num⟩

end Paper7.NativePrimePairSelect
#print axioms Paper7.NativePrimePairSelect.selected
