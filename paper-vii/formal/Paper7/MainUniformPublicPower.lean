import Paper7.MainUniformLabelMachine

/-! Materialize a variable-base public power from its base, exponent
and an established unary bound. Every iteration multiplies the
current unary value; the bound prevents an oversized intermediate. -/
noncomputable section
namespace Paper7.MainUniform.PublicPower
open NativeDfsControl NativeDfsControl.Files Numbers
open CircuitLanguages CircuitLanguages.Preparation

structure Input where
  b : ℕ
  e : ℕ
  cap : ℕ
  base_pos : 0<b
  steps : 0<e
  fits : b^e≤cap
def Input.file (v:Input):Word:=pair (tally v.b) (pair (tally v.e) (tally v.cap))
def Input.frame (v:Input) (j:ℕ):Word:=pair v.file (pair (tally j) (tally (v.b^j)))
abbrev Live:=Σv:Input,Fin v.e
def source (a:Live):Word:=a.1.frame a.2.val

theorem step:Computes source (fun a=>decide (a.2.val+1=a.1.e)::a.1.frame (a.2.val+1)):=by
  have src:Computes source source:=(copy source).computes
  have n:N source (fun a=>a.2.val+1):=plus src.second.first (const source 1)
  have e:N source (fun a=>a.1.e):=src.first.second.first
  have z:=mul src.second.second src.first.first
  apply ((equals n e).append (src.first.both (n.both z))).congr;intro a
  simp only [Input.frame,pow_succ,List.cons_append,List.nil_append]

theorem power:Computes Input.file (fun v=>tally (v.b^v.e)):=by
  have small (v:Input) (j:ℕ) (h:j≤v.e):(v.frame j).length≤8*(v.file.length+1):=by
    have bound:v.b^j≤v.cap:=(Nat.pow_le_pow_right v.base_pos h).trans v.fits
    have sz:v.file.length=2*v.b+2*v.e+v.cap+2:=by
      simp only [Input.file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
    simp only [Input.frame,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
  apply Loops.bounded Input.file _ Input.e Input.frame Input.steps 8 1 (fun v j h=>by
    simpa only [pow_one] using small v j h) 1 1 (fun v=>by
      simp only [Input.file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,pow_one,Nat.one_mul];omega)
    _ (copy _).second.second step
  apply ((copy Input.file).both ((constant _ []).both (constant _ [true]))).congr
  intro v;simp only [Input.frame,pow_zero];rfl

theorem from_ {α:Type} (s:α→Word) (b e cap:α→ℕ) (p:∀x,0<b x) (q:∀x,0<e x) (small:∀x,b x^e x≤cap x)
    (base:N s b) (exp:N s e) (limit:N s cap):N s (fun x=>b x^e x):=by
  let f:=fun x=>(⟨b x,e x,cap x,p x,q x,small x⟩:Input)
  exact (base.both (exp.both limit)).then_ (power.reindex f)

end Paper7.MainUniform.PublicPower
#print axioms Paper7.MainUniform.PublicPower.power
