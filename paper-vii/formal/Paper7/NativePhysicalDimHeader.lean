import Paper7.NativePhysicalPacketDimensions

/-! The original seventeen evaluator dimensions and the two output
coordinates occupy their specified header positions. The measured
row count and column count are inserted at their original indices. -/
namespace Paper7.NativePhysicalSlots.File
open ModeLabels FinitePrecision NativePackets NativeTiles SelectedRows
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

theorem numeric_header (w ell n a B E d K p g t q i c r:ℕ):
    let v:=env w ell n a B E d K p g t q i
    measuredHeader (Family.Window.args headDims v) c r=
      NativePacketThreshold.values (NativePacketWeight.parameters w ell n a d c K w.size 5 g 64 r (NativePacketWeight.choiceWidth d K) t) q i:=by
  let old:=sourceDims w ell n a B E d K p g t q i
  let v:=env w ell n a B E d K p g t q i
  have orig_ (j:Fin 13):(orig j).eval v=old j:=original_value j old B w K a d
  obtain ⟨_,width_,mode_,side_,half_⟩:=calculated old B w K a d
  have span_:span.eval v=2^(d+1):=by
    change half.eval v=2^d at half_;rw [span,Term.times_value,half_,pow_succ];change 2*2^d=2^d*2;omega
  dsimp only;funext j;fin_cases j
  · exact orig_ 0
  · exact orig_ 1
  · exact orig_ 2
  · exact orig_ 3
  · exact orig_ 6
  · rfl
  · exact orig_ 7
  · exact width_
  · exact span_
  · exact half_
  · rfl
  · exact orig_ 9
  · rfl
  · rfl
  · change (orig 6).eval v+1+modeWidth.eval v=d+1+K.size;change modeWidth.eval v=K.size at mode_;rw [orig_,mode_];rfl
  · exact orig_ 10
  · exact side_
  · exact orig_ 11
  · exact orig_ 12

theorem identified (e:Locations a B E) (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64)
    (w ell n K:ℕ) (t:Word (a+1)) (q i:ℕ):
    let v:=env w ell n a B E d.val K p.val g.val t.val q i
    let L:=(fromEdges e).tile (symbols z d) d.val
    let cols:=(slots (colMask (fromEdges e) (symbols z d) d.val p g)).length
    let rows:=(slots (rowMask (fromEdges e) (symbols z d) d.val p g)).length
    measuredHeader (Family.Window.args headDims v) cols rows=
      NativePacketThreshold.values (NativePacketWeight.parameters w ell n a d.val cols K w.size 5 g.val 64 (L.rows p g)
        (NativePacketWeight.choiceWidth d.val K) t.val) q i:=
  numeric_header ..

theorem head_bound (e:Locations a B E) (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64)
    (w ell n K:ℕ) (t:Word (a+1)) (q i:ℕ) (fits:2^a≤E+1):
    let v:=env w ell n a B E d.val K p.val g.val t.val q i
    let U:=budget w ell n a B E d.val K p.val g.val t.val q i
    ∀j,(headDims j).eval v≤U:=by
  let v:=env w ell n a B E d.val K p.val g.val t.val q i
  let U:=budget w ell n a B E d.val K p.val g.val t.val q i
  let P:=fromEdges e;let s:=symbols z d
  let c:=(slots (colMask P s d.val p g)).length;let r:=(slots (rowMask P s d.val p g)).length
  let actual_:=actual P s w ell n d.val K t p g
  have small:=dimensions P s w ell n d.val K t p g d.isLt
  have cap:64+2*2^a+w+ell+n+K+q+i<U:=(ceilings w ell n a B E d.val K p.val g.val t.val q i fits d.isLt).1
  have full:=identified e z p d g w ell n K t q i
  change measuredHeader (Family.Window.args headDims v) c r=NativePacketThreshold.values actual_ q i at full
  dsimp only;intro j
  by_cases col:j=5
  · subst j;exact Nat.zero_le _
  by_cases row:j=13
  · subst j;exact Nat.zero_le _
  have point:=congrFun full j
  rw [measuredHeader,if_neg col,if_neg row] at point
  change (headDims j).eval v≤U
  rw [show (headDims j).eval v=NativePacketThreshold.values actual_ q i j from point]
  by_cases in_:j.val<17
  · let z:Fin 17:=⟨j.val,in_⟩
    have rep:j=Fin.castAdd 2 z:=Fin.ext rfl
    rw [rep,NativePacketThreshold.values,Fin.append_left];exact (small z).trans (by omega)
  · let z:Fin 2:=⟨j.val-17,by have:=j.isLt;omega⟩
    have rep:j=Fin.natAdd 17 z:=by apply Fin.ext;change j.val=17+(j.val-17);omega
    rw [rep,NativePacketThreshold.values,Fin.append_right]
    have cut (u:Fin 2):![q,i] u≤U:=by fin_cases u <;>first | exact (show q≤U by omega) | exact (show i≤U by omega)
    exact cut _

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.identified
#print axioms Paper7.NativePhysicalSlots.File.head_bound
