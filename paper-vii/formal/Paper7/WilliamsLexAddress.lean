import Paper7.WilliamsTableauRawCompiler

noncomputable section
namespace Paper7.WilliamsLex
open MainUniform.Labels MainUniform MainUniform.Numbers MainUniform.SumDispatch NativeDfsControl NativeDfsControl.Files
open FiniteThreshold CircuitEncoding WilliamsTableau
theorem address_eq {w:ℕ} (i:Fin (2^w)) (y:Fin w→Bool):
    Code.field w i.val=List.ofFn y ↔ i=⟨number y,number_lt y⟩:=by
  constructor
  · intro h;apply Fin.ext;exact (number_digits w _ i.isLt).symm.trans (congrArg number (List.ofFn_injective h))
  · rintro rfl;apply congrArg List.ofFn;apply number_injective;exact number_digits w _ (number_lt y)
theorem numeric {α:Type} {s:α→Files.Word} (w:α→ℕ) (y:(x:α)→Fin (w x)→Bool)
    (width:N s w) (capacity:N s (fun x=>2^w x)) (address:Computes s (fun x=>List.ofFn (y x))):
    N s (fun x=>number (y x)):=by
  let n:=fun x=>2^w x
  let row:=key s (n:=n)
  have old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have idx:N row (fun j:Item n=>j.2.val):=(copy row).computes.second
  have tag:=Fields.unary (w:=w∘Sigma.fst) (n:=fun j:Item n=>j.2.val) (fun j=>j.2.isLt)
      (old.then_ (width.reindex Sigma.fst)) idx
  have eq_:=MeasurementVector.equal_ tag (old.then_ (address.reindex Sigma.fst))
  let val:=fun (x:α) (i:Fin (n x))=>if Code.field (w x) i.val=List.ofFn (y x) then i.val else 0
  have field:N row (fun j:Item n=>val j.1 j.2):=by
    apply (chooseN eq_ idx (const row 0)).congr;intro j;simp only [val,Function.comp_apply,decide_eq_true_eq]
  apply (sumFin s n val (fun _=>Nat.two_pow_pos _) capacity field).congr
  intro x;apply congrArg tally
  simp only [val,address_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
structure Lookup where
  w:ℕ
  table:Fin (2^w)→Bool
  y:Fin w→Bool
namespace Lookup
def file (q:Lookup):Files.Word:=pair (List.ofFn q.table) (List.ofFn q.y)
def value (q:Lookup):Bool:=q.table ⟨number q.y,number_lt q.y⟩
theorem read_:Computes file (fun x=>[x.value]):=by
  have data_:Computes file (fun q=>List.ofFn q.table):=(copy file).computes.first
  have addr:Computes file (fun q=>List.ofFn q.y):=(copy file).computes.second
  have width:N file w:=((NativeValueOracle.Capped.totalize addr).length_.computes).congr (fun q=>congrArg tally (List.length_ofFn ..))
  have cap:N file (fun q=>2^q.w):=((NativeValueOracle.Capped.totalize data_).length_.computes).congr (fun q=>congrArg tally (List.length_ofFn ..))
  exact FilterRank.bit_ file (fun q=>2^q.w) table (fun q=>⟨number q.y,number_lt q.y⟩) data_ (numeric w y width cap addr)
end Lookup
theorem lookup_verifier:∃V:ReductionLanguages.Verifier,∀(w:ℕ)(u:Fin (2^w)→Bool)(y:Fin w→Bool),
    ReductionLanguages.Accepts V.decider (ReductionLanguages.pair (CircuitLanguages.Fields.word (List.ofFn u)) y)↔
      u ⟨number y,number_lt y⟩=true:=by
  obtain ⟨V,file⟩:=WilliamsTableau.verifier_of_file (NativeValueOracle.Capped.totalize Lookup.read_)
  refine ⟨V,?_⟩;intro w u y
  have inp:=CircuitLanguages.Preparation.ShortWitness.pair_data (List.ofFn u) y
  exact inp ▸ file ⟨w,u,y⟩
end Paper7.WilliamsLex
#print axioms Paper7.WilliamsLex.numeric
#print axioms Paper7.WilliamsLex.lookup_verifier
