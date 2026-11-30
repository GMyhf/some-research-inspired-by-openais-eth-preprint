import Paper7.FourCloneMomentBaselineDecode
import Paper7.FourCloneMomentGeometry

/-! The public position of each input pin selects its own row of
the integer interpolation matrix. The output vector for one tile
is shared by every one of its pins. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativeNetwork NativePackets ModeLabels Locations
open scoped Classical BigOperators Polynomial
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {p a B r:ℕ} {f:(Word p)[X]} (hf:f.Monic) (hd:0<f.natDegree) (σ:V→Bool)
  (F:Packing (network G regular (NativeWord.Root f) σ) a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (separate:Routing.separate F)
  (volume:B*2^a≤3*Fintype.card (Wire G)) (width:7*Fintype.card (Wire G)+2^a*((2^a).log2+1)<p)
include hd pr separate volume width in
theorem result_pin (v:V) (miss:∀w,¬Routing.last_ F (pinWire G w))
    (apart:let t:=tileOf G regular σ F O v;src s t.1 t.2.2≠dst s t.1 t.2.2):
    let t:=tileOf G regular σ F O v;let u:=t.2.2;let k:=t.1;let g:=src s k u
    let pins:=positions G regular σ F O (k,g,u)
    let idx:=fun j:Fin pins.card=>O.tiles.indices k g u (enumerate pins j).val
    ∃i:Fin pins.card,∃order:Fin pins.card→Fin p,(∀j,(order j).val=j.val) ∧
      (∀j,∃q:NativeDfsBudget.Original.Screened s 0 p 1,NativeDfsBudget.Original.address s q.val=Mode.singleton s k u (order j)) ∧
      usingBase idx (NativeWord.read hf (baselineFile G regular σ F O s live g))
        (fun b=>known G regular σ F O (k,g,u) b.val) (fun b=>(NativeWord.read hf (singletonFile G regular σ F O s live k u (order b)):ℤ)) i=σ v:=by
  let t:=tileOf G regular σ F O v
  let t':TileKey B r:=(t.1,src s t.1 t.2.2,t.2.2)
  have actual:t=t':=Prod.ext rfl (Prod.ext (printed_owner G regular σ F O s pr v) rfl)
  let w:owners G regular σ F O t':=⟨v,actual⟩
  let j:=seatOf G regular σ F O t' w;let pins:=positions G regular σ F O t'
  have here:allPorts G regular σ F O ⟨t',j⟩=pinWire G v:=seat_wire G regular σ F O t' w
  let j':pins:=⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,here⟩⟩
  let i:Fin pins.card:=(enumerate pins).symm j'
  obtain ⟨order,fit,issued,rec_⟩:=measured G regular hf hd σ F O s live pr separate volume width t.1 t.2.2 apart miss
  refine ⟨i,order,fit,issued,(congrFun rec_ i).trans ?_⟩
  have pin:(enumerate pins i).val=j:=congrArg Subtype.val ((enumerate pins).apply_symm_apply j')
  change signAt G regular σ F O t' (enumerate pins i).val=_
  rw [pin,signAt,here];rfl
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.result_pin
