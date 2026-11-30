import Paper7.WordClassOriginalEquivalence

noncomputable section
namespace Paper7.WordClass.VariableFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Physical
open Advice
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 800000

def cap (C e n:ℕ):=C*(n+1)^e
def width_ (C e n:ℕ):=2*cap C e n+1
def frame (b:ℕ) (y:W):=Files.pair y (tally (2*(b-y.length)))
def bits (b:ℕ) (y:W):Fin (2*b+1)→Bool:=fun i=>(frame b y)[i.val]?.getD false

theorem exact_frame (b:ℕ) (y:W) (fits:y.length≤b):
    List.ofFn (bits b y)=frame b y:=by
  have size:(frame b y).length=2*b+1:=by simp only [frame,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using size.symm
  · intro i h h'
    simp only [List.getElem_ofFn,bits,List.getElem?_eq_getElem h',Option.getD_some]

theorem budget {s:α→W} {n:α→ℕ} (C e:ℕ) (h:Num s n):Num s (fun a=>cap C e (n a)) :=
  Capped.totalize (MainUniform.Numbers.mul (constant s (tally C)).computes
    (MainUniform.Numbers.timesPower e h.successor.computes))

theorem fields {s y:α→W} {b:α→ℕ} (wide:Num s b) (value:Prints s y) (enough:∀a,(y a).length≤b a):
    Prints s (fun a=>List.ofFn (bits (b a) (y a))):=by
  have fill:=Capped.totalize (MainUniform.Numbers.mul (constant s (tally 2)).computes
    (MainUniform.Numbers.minus wide.computes value.length_.computes))
  exact (value.both fill).congr (fun a=>(exact_frame _ _ (enough a)).symm)

theorem unpack {s y:α→W} {b:α→ℕ} (p:Prints s (fun a=>List.ofFn (bits (b a) (y a)))) (enough:∀a,(y a).length≤b a):
    Prints s y := by
  have framed:Prints s (fun a=>frame (b a) (y a)):=p.congr (fun a=>exact_frame _ _ (enough a))
  exact framed.first

def finiteWords {α:Type} (s y:α→W):Prop:=
  ∃C e:ℕ,(∀a,(y a).length≤cap C e (s a).length) ∧
    OutputWords s (width_ C e) (fun a=>bits (cap C e (s a).length) (y a))

theorem advised_size {s y:α→W} (h:Advised s y):∃C e:ℕ,∀a,(y a).length≤cap C e (s a).length:=by
  obtain ⟨ad,small,run⟩:=h
  obtain ⟨A,d,est⟩:=run.size_bound
  have total:=(((PolyBound.constant 2).mul PolyBound.identity).add small).add (PolyBound.constant 1)
  obtain ⟨C,e,upper⟩:=(PolyBound.constant A).mul ((total.add (PolyBound.constant 1)).pow d)
  refine ⟨C,e,fun a=>(est a).trans ?_⟩
  have h:=upper (s a).length
  simpa only [NativeDfsLeaf.Product.pair_size,id_eq,cap] using h

theorem nonuniform_FP {s y:α→W}: finiteWords s y ↔ Advised s y:=by
  constructor
  · rintro ⟨C,e,fit,word⟩
    obtain ⟨ad,small,reader⟩:=to_advice ((words_circuits _).mp word)
    exact ⟨ad,small,unpack reader fit⟩
  · intro h
    obtain ⟨C,e,fit⟩:=advised_size h
    obtain ⟨ad,small,run⟩:=h
    let src:=fun a=>Files.pair (s a) (ad (s a).length)
    have raw:Num src (fun a=>(s a).length):=(copy src).first.length_
    have get:=fields (budget C e raw) run fit
    have out:Advised s (fun a=>List.ofFn (bits (cap C e (s a).length) (y a))):=⟨ad,small,get⟩
    have cap_:PolyBound (cap C e):=⟨C,e,fun _=>le_rfl⟩
    have sz:PolyBound (width_ C e):=((PolyBound.constant 2).mul cap_).add (PolyBound.constant 1)
    exact ⟨C,e,fit,(words_circuits _).mpr (of_advice sz out)⟩

def uniformWords (on:Promise) (y:Input→W):Prop:=
  ∃C e:ℕ,(∀a:Uniform.ValidInput on,(y a.1).length≤cap C e a.1.1) ∧
    Uniform.words (width_ C e) on (fun n x=>bits (cap C e n) (y ⟨n,x⟩))

theorem uniform_FP (on:Promise) (y:Input→W):
    uniformWords on y ↔ Prints (fun a:Uniform.ValidInput on=>Fields.bits a.1) (fun a=>y a.1):=by
  constructor
  · rintro ⟨C,e,fit,native⟩
    exact unpack (Uniform.forward native) fit
  · intro run
    obtain ⟨C,e,estimate⟩:=run.size_bound
    have fit (a:Uniform.ValidInput on):(y a.1).length≤cap C e a.1.1:=by
      simpa only [Fields.bits,List.length_ofFn,cap] using estimate a
    let s:=fun a:Uniform.ValidInput on=>Fields.bits a.1
    have size:Num s (fun a=>a.1.1):=(copy s).length_.congr (fun a=>by simp [s,Fields.bits])
    have get:=fields (budget C e size) run fit
    have q:Num tally (width_ C e):=(Capped.totalize (MainUniform.Numbers.mul (constant tally (tally 2)).computes
      (budget C e (copy tally)).computes)).successor
    refine ⟨C,e,fit,Uniform.reverse q ?_⟩
    exact get

end Paper7.WordClass.VariableFiles
#print axioms Paper7.WordClass.VariableFiles.nonuniform_FP
#print axioms Paper7.WordClass.VariableFiles.uniform_FP
