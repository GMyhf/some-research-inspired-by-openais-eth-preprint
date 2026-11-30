import Paper7.DNNFExplicitNativeChartSizes

/-! The physical page is an ordered pair of radix-64 words and a
copy serial. Flattening a seat retains the whole slot word. The public
chart with turned ownership labels is invertible at exactly that slot. -/
namespace Paper7.DNNF.Explicit.NativeSeatWords
open SourceSeats PermissionExposedFirstFit
structure Address where
  row:ℕ
  col:ℕ
  copy:ℕ
  slot:ℕ
  deriving DecidableEq

def copyID (c:Copies b):ℕ:=(finProdFinEquiv c).val
def raw (s:Seat a 64 b):Address:=
  ⟨(finFunctionFinEquiv s.1.1.1).val,(finFunctionFinEquiv s.1.1.2).val,copyID s.1.2,s.2.val⟩
def owned (s:Seat a 64 b):Address:=
  ⟨(finFunctionFinEquiv (cell s).1).val,(finFunctionFinEquiv (cell s).2).val,copyID s.1.2,s.2.val⟩

theorem compact (c:Copies b) (x:Slot a):((within a b).symm (c,x)).val=copyID c*(2^a)+x.val:=by
  change x.val+2^a*copyID c=_;ring

theorem raw_inj:Function.Injective (raw (a:=a) (b:=b)):=by
  intro x y eq
  exact Prod.ext (Prod.ext (Prod.ext (finFunctionFinEquiv.injective (Fin.ext (congrArg Address.row eq)))
    (finFunctionFinEquiv.injective (Fin.ext (congrArg Address.col eq))))
    (finProdFinEquiv.injective (Fin.ext (congrArg Address.copy eq)))) (Fin.ext (congrArg Address.slot eq))

theorem inverse (s:Seat a 64 b):turn s.2 (cell s)=s.1.1:=turn_turn ..
theorem reflect (s:Seat a 64 b):
    raw (ExposureSeats.reverseSeat a 64 b s)=⟨(raw s).col,(raw s).row,(raw s).copy,2^a-(s.2.val+1)⟩:=rfl

def baseline (a h:ℕ) (pos:0<a) (s:Seat a 64 (OrdinaryMenu.baselineQuarter a h)):
    Seat a 64 (2*OrdinaryMenu.baselineQuarter a h):=
  ((s.1.1,(NativeMarker.split a h pos).symm (.inl s.1.2)),s.2)
def marked (a h:ℕ) (pos:0<a) (base:Cell a 64) (group:Fin h) (batch:MarkerBatch.Batch a) (idx:Slot a):
    Seat a 64 (2*OrdinaryMenu.baselineQuarter a h):=
  ((base,(NativeMarker.split a h pos).symm (.inr (group,batch))),idx)

theorem unmarked (a h:ℕ) (pos:0<a) (c:Copies (OrdinaryMenu.baselineQuarter a h)):
    copyID ((NativeMarker.split a h pos).symm (.inl c))=copyID c:=by
  simp only [copyID,NativeMarker.split,Equiv.symm_trans_apply,Equiv.sumCongr_symm,
    Equiv.symm_symm,Equiv.sumCongr_apply,Sum.map_inl,Equiv.apply_symm_apply];rfl

theorem marked_copy (a h:ℕ) (pos:0<a) (g:Fin h) (b:MarkerBatch.Batch a):
    copyID ((NativeMarker.split a h pos).symm (.inr (g,b)))=
      OrdinaryMenu.baselineQuarter a h*4+g.val*NativeMarker.batchSize a+(NativeMarker.batchNum a b).val:=by
  change (finProdFinEquiv (finProdFinEquiv.symm _)).val=_
  rw [Equiv.apply_symm_apply]
  change OrdinaryMenu.baselineQuarter a h*4+((NativeMarker.batchNum a b).val+NativeMarker.batchSize a*g.val)=_;ring

theorem batch_number (b:MarkerBatch.Batch a):
    (NativeMarker.batchNum a b).val=(((NativeMarker.vectorNum a b.1).val*2+b.2.1.val)*2^a+(NativeMarker.vectorNum a b.2.2).val):=by
  change (NativeMarker.vectorNum a b.2.2).val+2^a*(b.2.1.val+2*(NativeMarker.vectorNum a b.1).val)=_;ring

theorem base_at (a h:ℕ) (pos:0<a) (s:Seat a 64 (OrdinaryMenu.baselineQuarter a h)):
    raw (baseline a h pos s)=raw s:=by
  exact congrArg (fun q=>Address.mk (raw s).row (raw s).col q s.2.val) (unmarked a h pos s.1.2)

end Paper7.DNNF.Explicit.NativeSeatWords
#print axioms Paper7.DNNF.Explicit.NativeSeatWords.marked_copy
