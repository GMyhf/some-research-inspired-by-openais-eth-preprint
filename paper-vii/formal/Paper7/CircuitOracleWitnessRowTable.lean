import Paper7.CircuitOracleWitnessRowBody

namespace Paper7.CircuitLanguages.Relativized.WitnessPlan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Gates Counter.MarkScan CompactWords CompactMemory WitnessSearch

def main (P : Params d):WitnessRows.Plan d:=
  WitnessRows.append (WitnessRows.one (heading P))
    (WitnessRows.append (WitnessRows.many P.w (switch P))
    (WitnessRows.append (WitnessRows.many (P.g.plus (.constant 1)) (fun _=>copyField P (countField P P.w)))
    (WitnessRows.append (WitnessRows.one (copyField P (savedRoot P)))
      (WitnessRows.append (bodyPlan P) (WitnessRows.one (countField P P.w))))))

theorem main_fits (P : Params d) (c : Circuit w) (v : Fin d→ℕ) (m : ℤ→Bool) (h:Known P c v m):
    WitnessRows.Fits (main P) v m (rows c):=by
  let B:=oldWidth c+1
  have fieldw:=numeral P c v m h P.w w h.w_ (by omega)
  have switchRows:WitnessRows.Fits (WitnessRows.many P.w (switch P)) v m
      ((List.finRange w).map (fun i=>testBytes B w i.val none)):=by
    refine ⟨by simpa only [WitnessRows.many,List.length_map,List.length_finRange] using h.w_,?_⟩
    intro i j hi
    have short:i.eval v<w:=by simpa only [List.length_map,List.length_finRange] using hi
    simp only [WitnessRows.many,WitnessRows.slot_value _ _ _ _ (switched P c v m h i _ rfl short),List.getElem_map,List.getElem_finRange];rfl
  have copies_:WitnessRows.Fits (WitnessRows.many (P.g.plus (.constant 1)) (fun _ : Term d=>copyField P (countField P P.w))) v m
      (List.replicate (c.gates+1) (copyBytes B w)):=by
    refine ⟨by simp only [WitnessRows.many,Term.plus,Term.eval,Bin.eval,h.g_,List.length_replicate],?_⟩
    intro i j hi
    simp only [WitnessRows.many,WitnessRows.slot_value _ _ _ _ (copied_field P c v m h _ _ fieldw),List.getElem_replicate];rfl
  exact WitnessRows.appended (WitnessRows.single _ _ _ _ (headed P c v m h))
    (WitnessRows.appended switchRows (WitnessRows.appended copies_ (WitnessRows.appended
    (WitnessRows.single _ _ _ _ (copied_field P c v m h _ _ (root P c v m h)))
    (WitnessRows.appended (body_fits P c v m h) (WitnessRows.single _ _ _ _ fieldw)))))

def coordinates (N : Term k):Params (k+5):=⟨N.up.up.up.up.up,(QuerySegments.last k).up.up.up.up,
  (QuerySegments.last (k+3)).up,(QuerySegments.last (k+1)).up.up.up,QuerySegments.last (k+4)⟩
def local_ (N i j : Term k):=WitnessRows.closed (main (coordinates N)) i.up.up.up.up.up j.up.up.up.up.up
def cell (N i j : Term k):CompactOutput.Slot k:=⟨WitnessSource.resolve N (local_ N i j).mask,WitnessSource.resolve N (local_ N i j).data⟩

theorem cell_value (c : Circuit w) (N i j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (state:InputState c (N.eval v) m) (real_:N.eval v=3*(File.write c).length+w+1):
    (cell N i j).see v m=((rows c)[i.eval v]?).bind (fun row=>row[j.eval v]?):=by
  let V:=extend (extend (extend (extend (extend v (oldWidth c)) c.gates) (names c).length) w) (File.write c).length
  let P:=coordinates N
  have ev:P.N.eval V=N.eval v:=by simp only [P,coordinates,V,Term.lifted]
  have h:Known P c V m:=
    ⟨ev ▸ state,ev.trans real_,by simp only [P,coordinates,V,Term.lifted,QuerySegments.last_at],
      by simp only [P,coordinates,V,Term.lifted,QuerySegments.last_at],by simp only [P,coordinates,V,Term.lifted,QuerySegments.last_at],
      by simp only [P,coordinates,V,QuerySegments.last_at]⟩
  have localValue:=WitnessRows.closed_value (main P) (rows c) V m (main_fits P c V m h) i.up.up.up.up.up j.up.up.up.up.up
  rw [cell,CompactOutput.Slot.see,WitnessSource.resolved c N _ v m state real_,WitnessSource.resolved c N _ v m state real_]
  change (local_ N i j).see V m=_
  simpa only [local_,P,V,Term.lifted] using localValue

end Paper7.CircuitLanguages.Relativized.WitnessPlan
#print axioms Paper7.CircuitLanguages.Relativized.WitnessPlan.cell_value
