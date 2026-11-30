import Paper7.NativeDfsScatteredSpins
/-! Obtain both widths by measuring the two actual fields and print
the whole expanded spin word by a single ordinary tape program. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Scatter
open NativePhysicalSlots NativePhysicalSlots.Stream NativeBinary PermissionExposedCompactRank
open PermissionBarePrefixMachine PermissionExposedShiftMachine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem written (a:Input):
    let v:=a.values;let m:=rows 0 (memory a.raw) ((grid narrow total).rows v)
    text_ (a.n+1) m (cap.eval v) scatterPlan v=a.out:=by
  classical
  let v:=a.values;let m₀:=memory a.raw;let m:=rows 0 m₀ ((grid narrow total).rows v);let C:=cap.eval v
  obtain ⟨bits,flags⟩:=view_split m₀ 0 (List.ofFn a.bits) (List.ofFn a.flags) (memory_view a.raw)
  simp only [List.length_ofFn,Nat.zero_add] at bits flags
  have old:∀j:Fin a.size,m₀ (j.val:ℕ)=a.bits j:=by
    simpa only [Nat.zero_add] using view_field m₀ 0 a.size a.bits bits
  have oldFlags:∀j:Fin a.n,m₀ (a.size+j.val:ℕ)=a.flags j:=view_field m₀ a.size a.n a.flags flags
  have set_ (i:ℕ) (hi:i<total.eval v):m₀ (narrow.eval v+i:ℕ)=extendFlags a.flags i:=by
    change i<a.n at hi;rw [extendFlags,dif_pos hi];exact oldFlags ⟨i,hi⟩
  obtain ⟨keep,values⟩:=generated narrow total v m₀ (extendFlags a.flags) set_
  have base_:(base narrow total).eval v=a.size+a.n:=rfl
  have table_:table.eval v=a.size+a.n+1+(a.n+1):=rfl
  have area:C=table.eval v+(a.n+1)*(a.n+1):=ceiling a
  have room:a.size+a.n≤C:=by omega
  have data (j:Fin a.size):m (j.val:ℕ)=a.bits j:=(keep _ (base_ ▸ (show j.val<a.size+a.n by have:=j.isLt;omega))).trans (old j)
  have fb (j:Fin a.n):m (a.size+j.val:ℕ)=a.flags j:=(keep _ (base_ ▸ (show a.size+j.val<a.size+a.n by have:=j.isLt;omega))).trans (oldFlags j)
  let T:=test narrow.up table.up stride.up index
  have each (j:Fin a.n):text_ (a.n+1) m C (put T) (extend v j.val)=[a.positions j]:=by
    rw [one_];congr 1;apply determined
    apply at_position a m C narrow.up total.up table.up stride.up index (extend v j.val) j
    · rw [Term.lifted];rfl
    · rw [Term.lifted];rfl
    · rw [Term.lifted];rfl
    · exact index_value ..
    · simpa only [Term.lifted] using room
    · rw [Term.lifted];exact area.ge
    · exact fb
    · exact data
    · simpa only [Term.lifted] using values
  change text_ _ m C (times total (put T)) v=List.ofFn a.positions
  rw [repeat_ _ _ _ _ _ _ (show total.eval v≤a.n+1 from Nat.le_succ _),show total.eval v=a.n from rfl,←List.map_coe_finRange,List.flatMap_map]
  calc (List.finRange a.n).flatMap _=(List.finRange a.n).flatMap (fun j=>[a.positions j]):=List.flatMap_congr (fun j _=>each j)
       _=List.ofFn a.positions:=by rw [←List.map_eq_flatMap,←List.ofFn_eq_map]

theorem ordinary:Prints Input.source Input.out:=by
  let src:=copy Input.source
  let bits:=src.second;let flags:=src.first
  have raw:=bits.append flags
  have framed:Prints Input.source (fun i=>Fields.bits (RawFamily.binarySource (by decide:2≤252) i.values i.raw)):=by
    apply NativeDfsControl.Files.frame _ _ _ _ _ raw;intro j;fin_cases j
    · exact bits.length_.congr (fun i=>congrArg tally List.length_ofFn)
    · exact flags.length_.congr (fun i=>congrArg tally List.length_ofFn)
  obtain ⟨D,o,F,A,e,pr,output⟩:=Stream.physical (by decide:2≤252) (grid narrow total) scatterPlan stride cap
  exact framed.raw pr (fun a=> (output a.values a.raw (Nat.zero_lt_succ _)).trans (written a))
end Paper7.NativeDfsNetwork.Scatter
#print axioms Paper7.NativeDfsNetwork.Scatter.ordinary
