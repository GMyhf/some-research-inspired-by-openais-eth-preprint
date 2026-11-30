import Paper7.GlobalParityBareFour
import Paper7.GlobalParityDrawBudget

/-! The four independently sampled field/dual pairs are in bijection
with *all* fair bit strings of the requested length in their exact
printed order. No choice of basis or dimension is passed to a printer. -/
noncomputable section
namespace Paper7.GlobalParityFairWords
open GlobalParityBinaryTower GlobalParityOrdinary GlobalParityTrialBytes GlobalParityBareFour NativeBinary
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open scoped Classical
local instance (i:ℕ):Fintype (RawPair i):=inferInstanceAs (Fintype ((Fin (width i)→Bool)×(Fin (width i)→Bool)))
def word {i:ℕ} (r:Fin 4→RawPair i) (j:Fin (8*width i)):Bool:=(stream r)[j.val]'(by rw [stream_length];exact j.isLt)
theorem written {i:ℕ} (r:Fin 4→RawPair i):List.ofFn (word r)=stream r:=by
  apply List.ext_getElem
  · simp only [List.length_ofFn,stream_length]
  · intro j hj _;rw [List.getElem_ofFn];rfl
theorem block_unique {i:ℕ} {r s:RawPair i} (eq:block r=block s):r=s:=by
  have left_:=congrArg (List.take (width i)) eq;have right_:=congrArg (List.drop (width i)) eq
  have first (v:RawPair i):(block v).take (width i)=List.ofFn v.1:=by
    simpa only [List.length_ofFn,block] using (List.take_left (l₁:=List.ofFn v.1) (l₂:=List.ofFn v.2))
  have second (v:RawPair i):(block v).drop (width i)=List.ofFn v.2:=by
    simpa only [List.length_ofFn,block] using (List.drop_left (l₁:=List.ofFn v.1) (l₂:=List.ofFn v.2))
  exact Prod.ext (List.ofFn_injective (first r ▸ first s ▸ left_)) (List.ofFn_injective (second r ▸ second s ▸ right_))
theorem unique_ (i:ℕ):Function.Injective (@word i):=by
  intro r s eq;have same:stream r=stream s:=by rw [←written r,←written s,eq]
  let x:=Fields.word []
  have src:file x r []=file x s []:=by simp only [file,same]
  funext j;apply block_unique
  exact (layout x r [] j).2.2.2.symm.trans (src ▸ (layout x s [] j).2.2.2)
theorem space (i:ℕ):Fintype.card (Fin 4→RawPair i)=2^(8*width i):=by
  change Fintype.card (Fin 4→((Fin (width i)→Bool)×(Fin (width i)→Bool)))=_
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin,←pow_add,←pow_mul]
  congr 1;ring
def equivalence (i:ℕ):(Fin 4→RawPair i)≃(Fin (8*width i)→Bool):=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨unique_ i,by rw [space,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]⟩)
theorem printed {i:ℕ} (x:Input) (r:Fin (8*width i)→Bool):
    file x ((equivalence i).symm r) []=Counter.Tagged.pairWord (Fields.bits x) (List.ofFn r):=by
  have h:=written ((equivalence i).symm r)
  change List.ofFn (equivalence i ((equivalence i).symm r))=_ at h
  rw [Equiv.apply_symm_apply] at h
  simp only [file,Counter.Tagged.pairWord,List.length_ofFn,List.append_nil,Fields.bits,←h,List.append_assoc]
#print axioms equivalence
end Paper7.GlobalParityFairWords
end
