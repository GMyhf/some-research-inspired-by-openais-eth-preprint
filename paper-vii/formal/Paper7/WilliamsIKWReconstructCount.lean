import Paper7.WilliamsIKWReconstructInput
import Paper7.WilliamsIKWFieldTape

noncomputable section
namespace Paper7.WilliamsIKW.Reconstruction
open MainUniform MainUniform.Numbers MainUniform.SumDispatch MainUniform.SparseLogic
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitEncoding ReductionLanguages WilliamsTableau Residues
open scoped BigOperators
def Header.dense (h:Header) (f:Extension.Table h.m):Prop:=
  letI:Fact h.Q.Prime:=⟨h.prime⟩
  f∈Global.candidates (NW.allowed h.C) h.N
namespace Guess
def space (a:Guess):ℕ:=(R a).Q^(R a).m
abbrev Place:=Item space
def request:Place→Word:=key file
def point (u:Place) (j:Fin (R u.1).m):ℕ:=let q:=(R u.1).Q;(u.2.val/q^j.val)%q
def extension (u:Place):ℕ:=valueN (R u.1).Q u.1.tab (point u)
def challenge (u:Place):Word:=FieldTape.bytes (R u.1).Q (point u) (extension u)
def passed (u:Place):Prop:=Evaluator.value (ExplicitFile.word (R u.1).C) (challenge u)=true
def height (u:Place):ℕ:=(R u.1).m
def modulus (u:Place):ℕ:=(R u.1).Q
def inner (u:Item height):Word:=key request u
theorem old_:Computes request (file∘Sigma.fst):=source file space
theorem base_:N request modulus:=old_.then_ (q_.reindex Sigma.fst)
theorem dim_:N request height:=old_.then_ (m_.reindex Sigma.fst)
theorem cell_:N inner (fun z=>point z.1 z.2):=by
  have old:Computes inner (request∘Sigma.fst):=source request height
  have base:Computes inner (file∘fun z:Item height=>z.1.1):=old.then_ (old_.reindex Sigma.fst)
  have q:N inner (modulus∘Sigma.fst):=old.then_ (base_.reindex Sigma.fst)
  have total:N inner (fun z=>space z.1.1):=base.then_ (grid_.reindex (fun z:Item height=>z.1.1))
  have addr:N inner (fun z=>z.1.2.val):=old.then_ ((ordinal file space).reindex Sigma.fst)
  exact FieldTape.cell_file (s:=inner) (modulus∘Sigma.fst) (height∘Sigma.fst) (fun z=>space z.1.1)
    (fun z=>z.1.2) Sigma.snd (fun z=>(R z.1.1).prime.pos) (fun _=>le_rfl) q total addr (ordinal request height)
theorem computed_extension:N request extension:=by
  have f:Computes request (fun u=>List.ofFn u.1.tab):=old_.then_ (table.reindex Sigma.fst)
  exact value_file (s:=request) height modulus (fun u i=>u.1.tab i) point
    (fun u=>(R u.1).nonempty) (fun u=>(R u.1).prime.one_lt) dim_ base_ f cell_
theorem compiled_packet:Computes request challenge:=
  FieldTape.written (s:=request) modulus height extension point
    (fun u=>(R u.1).prime.pos) (fun u=>Nat.mod_lt _ (R u.1).prime.pos)
    (fun u _=>Nat.mod_lt _ (R u.1).prime.pos) base_ dim_ computed_extension cell_
theorem as_test {α:Type} {s:α→Word} (f:α→Bool) (u:Computes s (fun x=>[f x])):Test s (fun x=>f x=true):=by
  apply u.congr;intro x;congr 1;apply Bool.eq_iff_iff.mpr;exact yes.symm
theorem test:Test request passed:=by
  have src:Computes request (fun u=>ExplicitFile.word (R u.1).C):=old_.then_ (circuit.reindex Sigma.fst)
  exact as_test (fun u:Place=>Evaluator.value (ExplicitFile.word (R u.1).C) (challenge u)) (Evaluator.apply_ src compiled_packet)
theorem density_file:Test file (fun a=>(R a).dense a.function):=by
  have number:=count (s:=file) (n:=space) grid_ (fun a i=>passed ⟨a,i⟩) test
  apply replace (le_ grid_ (mul n_ number));intro a
  let h:=R a;letI:Fact h.Q.Prime:=⟨h.prime⟩
  let g:=FieldTape.grid h.Q h.m
  let C:=h.C
  let eq_ (i:Fin (space a)):passed ⟨a,i⟩↔Extension.value a.function (g i)∈NW.allowed C (g i):=by
    let p:Place:=⟨a,i⟩
    have pos:point p=fun j=>(g i j).val:=funext (fun j=>(FieldTape.grid_value h.Q h.m i j).symm)
    have val:extension p=(Extension.value a.function (g i)).val:=by
      unfold extension;rw [pos];exact extension_eq .. 
    have pack:challenge p=List.ofFn (Fiber.payload (g i) (Extension.value a.function (g i))):=by
      unfold challenge;rw [pos,val,FieldTape.payload_bytes];rfl
    change Evaluator.value (ExplicitFile.word C) (challenge p)=true↔_
    rw [pack,Evaluator.correct];simp [NW.allowed]
  have size_:(Finset.univ.filter (fun i:Fin (space a)=>truth (passed ⟨a,i⟩))).card=
      (Global.hits (NW.allowed C) a.function).card:=by
    classical
    apply Finset.card_bij (fun i _=>g i)
    · intro i hi;simpa only [Global.hits,Finset.mem_filter,Finset.mem_univ,true_and] using (eq_ i).mp (yes.mp (Finset.mem_filter.mp hi).2)
    · intro i _ j _ e;exact g.injective e
    · intro z hz;refine ⟨g.symm z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes.mpr ((eq_ _).mpr ?_)⟩,g.apply_symm_apply z⟩
      rw [g.apply_symm_apply];simpa only [Global.hits,Finset.mem_filter,Finset.mem_univ,true_and] using hz
  rw [size_];simp only [Header.dense,Global.candidates,Finset.mem_filter,Finset.mem_univ,true_and,ZMod.card]
  rfl
end Guess
end Paper7.WilliamsIKW.Reconstruction
#print axioms Paper7.WilliamsIKW.Reconstruction.Guess.density_file
