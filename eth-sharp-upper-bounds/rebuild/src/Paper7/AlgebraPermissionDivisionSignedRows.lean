import Paper7.AlgebraPermissionDivisionSignRows
import Paper7.NativeBinaryMemory

/-! Exact signed division as one printed row family on the original
signed inputs. The sign bit is canonical even for zero. -/
namespace Paper7.PermissionDivisionSignedRows
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionDivisionSign PermissionDivisionSweep
def d (w:ℕ):=2*w+2
def fin (w:ℕ):=base w (d w) (w+1)
def result (w:ℕ):=qslot w (d w) w
def rest (w:ℕ):=rslot w (d w) w
def sign (w:ℕ):=PermissionDivisionSignRows.out w (fin w)

def rows_ (w:ℕ):List Row:=PermissionDivisionSweep.rows_ w 0 w (d w)++
  PermissionDivisionSignRows.code_ w (2*w) (2*w+1) (result w) (fin w)

def family:Family 1:=
  let w:Term 1:=.var 0;let ax:=(Term.constant 2).times w
  let dd:=ax.plus (.constant 2);let q:=PermissionDivisionPrinter.qT w dd w
  let ff:=PermissionDivisionPrinter.baseT w dd (w.plus (.constant 1))
  .seq (PermissionDivisionPrinter.emitter w (.constant 0) w dd)
    (PermissionDivisionSignRows.emit w ax (ax.plus (.constant 1)) q ff)

theorem printed (w:ℕ):family.rows (fun _=>w)=rows_ w:=by
  simp [family,Family.rows,PermissionDivisionPrinter.printed,PermissionDivisionSignRows.printed,
    PermissionDivisionPrinter.qT,PermissionDivisionPrinter.baseT,PermissionDivisionPrinter.quoT,
    PermissionDivisionPrinter.tempT,PermissionDivisionPrinter.subT,PermissionDivisionPrinter.selT,
    Term.eval,Term.times_value,Term.plus,Bin.eval,rows_,d,result,fin,qslot,base,PermissionDivisionPhase.quo,
    PermissionDivisionPhase.temp,PermissionDivisionPhase.sub,PermissionDivisionPhase.sel,
    PermissionDivisionSelect.dest,PermissionDivisionPhase.stride]

def data_ (w:ℕ) (a b:ℤ):List Bool:=(BitStream.low w a.natAbs []++BitStream.low w b.natAbs [])++[neg a,neg b]

theorem input_ (w:ℕ) (a b:ℤ):
    let m:=memory (data_ w a b)
    view m 0 w=BitStream.low w a.natAbs [] ∧ view m w w=BitStream.low w b.natAbs [] ∧
      m (2*w:ℕ)=neg a ∧ m (2*w+1:ℕ)=neg b:=by
  let u:=BitStream.low w a.natAbs [];let v:=BitStream.low w b.natAbs []
  have lu:u.length=w:=by simp [u,BitStream.low_length]
  have lv:v.length=w:=by simp [v,BitStream.low_length]
  let m:=memory (data_ w a b)
  have h:=view_split m 0 (u++v) [neg a,neg b] (memory_view _)
  have parts:=view_split m 0 u v h.1
  have signs:=h.2
  rw [List.length_append,lu,lv,Nat.zero_add,show w+w=2*w by omega] at signs
  change m (2*w:ℕ)::m (2*w+1:ℕ)::[]=[neg a,neg b] at signs
  exact ⟨by simpa only [lu] using parts.1,by simpa only [lv,lu,Nat.zero_add] using parts.2,
    (List.cons.inj signs).1,(List.cons.inj (List.cons.inj signs).2).1⟩

theorem value (w:ℕ) (x y:ℤ) (nz:y≠0) (div:y∣x) (xw:x.natAbs<2^w) (yw:y.natAbs<2^w):
    let m:=memory (data_ w x y)
    let R:=rows 0 m (rows_ w)
    (∀j:ℕ,j<d w → R j=m j) ∧ view R (result w) w=BitStream.low w (x/y).natAbs [] ∧
      R (sign w)=neg (x/y) ∧ view R (rest w) w=BitStream.low w 0 []:=by
  let m:=memory (data_ w x y)
  let t:=rows 0 m (PermissionDivisionSweep.rows_ w 0 w (d w))
  obtain ⟨av,bv,ax,by_⟩:=input_ w x y
  have v:=run_value w 0 w (d w) x.natAbs y.natAbs m (Int.natAbs_pos.mpr nz) xw yw (by unfold d;omega)
    (by unfold d;omega) av bv
  obtain ⟨mag,bit,no⟩:=exact_ x y nz div
  have qfit:result w+w≤fin w:=(bounds ..).1
  have rfit:rest w+w≤fin w:=(bounds ..).2.1
  have fd:d w≤fin w:=(bounds ..).2.2
  have pre (j:ℕ) (hj:j<fin w):rows 0 t (PermissionDivisionSignRows.code_ w (2*w) (2*w+1) (result w) (fin w)) j=t j:=
    PermissionDivisionSignRows.before _ _ _ _ _ _ qfit j hj
  have a0:t (2*w:ℕ)=neg x:=(v.1 _ (by unfold d;omega)).trans ax
  have b0:t (2*w+1:ℕ)=neg y:=(v.1 _ (by unfold d;omega)).trans by_
  have sv:=PermissionDivisionSignRows.value w (2*w) (2*w+1) (result w) (fin w) (x.natAbs/y.natAbs) t
    (by unfold d at fd;omega) (by unfold d at fd;omega) qfit ((Nat.div_le_self ..).trans_lt xw) v.2.1
  rw [a0,b0,bit] at sv
  simp only [rows_,rows_append]
  refine ⟨fun j hj=>(pre j (hj.trans_le fd)).trans (v.1 j hj),?_,sv,?_⟩
  · exact (below_view t _ (fin w) (result w) w pre qfit).trans (v.2.1.trans (congrArg (fun z=>BitStream.low w z []) mag))
  · exact (below_view t _ (fin w) (rest w) w pre rfit).trans (v.2.2.trans (congrArg (fun z=>BitStream.low w z []) no))

#print axioms printed
#print axioms value
end Paper7.PermissionDivisionSignedRows
