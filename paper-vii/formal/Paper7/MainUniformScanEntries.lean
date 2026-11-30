import Paper7.MainUniformScanLayout
import Paper7.MainUniformSchedule
import Paper7.AlgebraBridgeOrdinaryCases

/-! The ordinary interface below reads an actual compact row number and local
variable number. Its mask and inverse-ordinal computations use the raw incidence file. -/
noncomputable section
namespace Paper7.MainUniform.ScanEntries
open MainLayout Scope ScanLayout FilterRank Characters MeasurementFiles Numbers Labels NativeDfsControl NativeDfsControl.Files
open scoped BigOperators

theorem amount {α:Type} (s:α→Word) (n:α→ℕ) (m:(x:α)→Fin (n x)→Bool)
    (count:N s n) (data_:Computes s (fun x=>List.ofFn (m x))):N s (fun x=>(active (m x)).card):=
  (all_prefix s n m n count count data_).congr (fun x=>congrArg tally (entire (m x)))

section
variable {α:Type} (s:α→Word) (C:α→Scope.Bounded) (raw:Computes s (fun x=>(C x).raw))
include raw

theorem copies:N s (fun x=>(C x).copies):=quot (mul (const s 2) (Input.arg s (fun x=>(C x).input) raw 2))
  (Walk.size_ s (fun x=>(C x).input) raw) (fun x=>(C x).size_pos)

theorem height (lo k:α→ℕ) (lower:N s lo) (span:N s k):N s (fun x=>(badIDs (C x) (lo x) (k x)).card):=
  amount s (fun x=>(C x).Size) _ (Walk.size_ s (fun x=>(C x).input) raw) (bad_mask s (fun x=>(C x).input) lo k raw lower span)

theorem size_ (t:(x:α)→Fin (C x).Q) (g:(x:α)→Fin (C x).r) (time:N s (fun x=>(t x).val)) (name:N s (fun x=>(g x).val)):
    N s (fun x=>(members (C x) (t x) (g x)).card):=
  amount s (fun x=>(C x).V) _ (Input.arg s (fun x=>(C x).input) raw 0) (block_file s (fun x=>(C x).input) t g raw time name)

theorem entry_ (lo k w:α→ℕ) (t:(x:α)→Fin (C x).Q) (g:(x:α)→Fin (C x).r)
    (j:(x:α)→Fin ((C x).copies*(badIDs (C x) (lo x) (k x)).card)) (v:(x:α)→Fin (members (C x) (t x) (g x)).card)
    (lower:N s lo) (span:N s k) (width:N s w) (bits:∀x,0<w x) (time:N s (fun x=>(t x).val)) (name:N s (fun x=>(g x).val))
    (row:N s (fun x=>(j x).val)) (col:N s (fun x=>(v x).val)):
    Words.Out s w (fun x=>entry (C x) (lo x) (k x) (t x) (g x) (j x) (v x)):=by
  let C':=fun x=>(C x).input
  let b:=fun x=>(badIDs (C x) (lo x) (k x)).card
  let a:=fun x=>finProdFinEquiv.symm (j x)
  have bp (x:α):0<b x:=(Nat.zero_le _).trans_lt (a x).2.isLt
  have back (x:α):split (C x).copies (b x) (C x).copies_pos (bp x) (j x).val=a x:=split_fin (j x) _ _
  have both:=split_file s _ b _ (fun x=>(C x).copies_pos) bp (copies s C raw) (height s C raw lo k lower span) row
  have d:N s (fun x=>(a x).1.val):=both.1.congr (fun x=>congrArg (fun z=>tally z.1.val) (back x))
  have h:N s (fun x=>(a x).2.val):=both.2.congr (fun x=>congrArg (fun z=>tally z.2.val) (back x))
  let label:=fun x=>badLabel (C x) (lo x) (k x) (a x).2
  have id_:N s (fun x=>((C x).code (label x)).val):=by
    apply (select_ s (fun x=>(C x).Size) (fun x=>excluded (C x).toSource (lo x) (k x)) (fun x=>(a x).2)
      (Walk.size_ s C' raw) h (bad_mask s C' lo k raw lower span)).congr
    intro x;exact congrArg (fun z:Fin (C x).Size=>tally z.val) (bad_code (C x) (lo x) (k x) (a x).2).symm
  let src:=fun x=>coordinates (C x) (t x) ⟨g x,v x⟩
  have col_:N s (fun x=>(src x).val):=select_ s (fun x=>(C x).V) (fun x=>block (C x).toSource (t x) (g x)) v
    (Input.arg s C' raw 0) col (block_file s C' t g raw time name)
  exact push_ s C label (fun x=>(a x).1) src w raw id_ d col_ bits width
end

/-! A zero-length group has the empty dot product. The fixed dispatcher also
handles this case physically. -/
theorem add_all {α:Type} (s:α→Word) (w n:α→ℕ) (f:(x:α)→Fin (n x)→ℤ) (bits:∀x,0<w x)
    (width:N s w) (len:N s n)
    (item:Words.Out (fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)) (w∘Sigma.fst) (fun z=>f z.1 z.2)):
    Words.Out s w (fun x=>∑i,f x i):=by
  let b:=fun x=>decide (0<n x)
  apply PermissionBridgeOrdinary.cases_file s _ b (lt_ (const s 0) len)
  · let v:={x:α//b x=false};have nz (x:v):n x.val=0:=by have z:=x.property;dsimp only [b] at z;exact Nat.eq_zero_of_not_pos (of_decide_eq_false z)
    apply (Taylor.zero_ (s∘Subtype.val (p:=fun x=>b x=false)) (w∘Subtype.val) (width.reindex Subtype.val)).congr
    intro x;have none:IsEmpty (Fin (n x.val)):=by rw [nz x];infer_instance
    simp only [Function.comp_apply,Finset.univ_eq_empty,Finset.sum_empty]
  · let v:={x:α//b x=true};let v':v→α:=Subtype.val
    let i:=(fun z:Σx:v,Fin (n x.val)=>(⟨z.1.val,z.2⟩:Σy,Fin (n y)))
    exact Words.Fold.apply_ (s∘v') (w∘v') (n∘v') (fun x=>f x.val) false (fun x=>bits x.val)
      (fun x=>of_decide_eq_true x.property) (width.reindex v') (len.reindex v') (item.reindex i)
end Paper7.MainUniform.ScanEntries
#print axioms Paper7.MainUniform.ScanEntries.entry_
#print axioms Paper7.MainUniform.ScanEntries.add_all
