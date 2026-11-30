import Paper7.MainUniformRecords

/-! Batch a dependent finite vector of arbitrary byte strings. The zero-row
case really returns an empty tape. No size or content oracle is needed. -/
noncomputable section
namespace Paper7.MainUniform.Records
open NativeDfsControl NativeDfsControl.Files Numbers Labels

theorem joined_ {α:Type} (s:α→Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→Word) (count:N s n)
    (item:Computes (fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)) (fun z=>f z.1 z.2)):
    Computes s (fun x=>(List.ofFn (f x)).flatten):=by
  let b:=fun x=>decide (0<n x)
  apply PermissionBridgeOrdinary.cases_file s _ b (lt_ (const s 0) count)
  · apply (constant _ []).computes.congr;intro x
    have z:n x.val=0:=Nat.eq_zero_of_not_pos (of_decide_eq_false x.property)
    have e:List.ofFn (f x.val)=[]:=List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,z])
    simp only [Function.comp_apply,e,List.flatten_nil]
  · let X:={x:α//b x=true};let v:X→α:=Subtype.val
    let r:=fun z:Σx:X,Fin (n x.val)=>(⟨z.1.val,z.2⟩:Σx,Fin (n x))
    let f':=fun (x:X) (j:ℕ)=>if h:j<n x.val then f x.val ⟨j,h⟩ else []
    have entries:Computes (fun z:Σx:X,Fin (n x.val)=>pair (s z.1.val) (tally z.2.val)) (fun z=>f' z.1 z.2.val):=
      (item.reindex r).congr (fun z=>by simp only [Function.comp_apply,r,f',dif_pos z.2.isLt])
    apply (((copy (s∘v)).computes.both (count.reindex v)).then_ (Computes.batch (s∘v) (n∘v) f' (fun x=>of_decide_eq_true x.property) entries)).congr
    intro x;change (List.range (n x.val)).flatMap (f' x)=(List.ofFn (f x.val)).flatten
    rw [←List.map_coe_finRange,List.flatMap_map,List.ofFn_eq_map,←List.flatMap_def]
    apply List.flatMap_congr;intro j _;simp only [f',dif_pos j.isLt]

theorem table {α:Type} (s:α→Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→Word) (count:N s n)
    (item:Computes (fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)) (fun z=>f z.1 z.2)):
    Computes s (fun x=>serial (List.ofFn (f x))):=by
  apply (joined_ s n (fun x j=>box (f x j)) count (box_ item)).congr
  intro x;simp only [serial,List.flatMap_def,List.map_ofFn,Function.comp_def]
end Paper7.MainUniform.Records
#print axioms Paper7.MainUniform.Records.joined_
#print axioms Paper7.MainUniform.Records.table
