import Paper7.MainUniformDualScan

/-! Actual mixed-radix words for all groups. Ranks address the legal measurement
alphabet bijectively; binary padding is charged and adds at most a square of
the original word count. Zero measurement dimension gives exactly one tuple. -/
noncomputable section
namespace Paper7.MainUniform.TupleWords
open NativeDfsControl NativeDfsControl.Files Numbers Labels MeasurementVector WorkTape

structure Grid where
  D : ℕ
  G : ℕ
  C : ℕ
  positive : 0<D
namespace Grid
def rad (p:Grid):ℕ:=2*p.D+1
def slots (p:Grid):ℕ:=p.G*p.C
def count (p:Grid):ℕ:=p.rad^p.slots
def e (p:Grid):ℕ:=width p.D*p.slots
def cap (p:Grid):ℕ:=2^p.e
def dims (p:Grid):Fin 3→ℕ:=![p.D,p.G,p.C]
def file (p:Grid):Word:=tuple p.dims
def padded (p:Grid):Word:=pair (tally p.cap) p.file
abbrev Tag (p:Grid):=Fin p.G→Fin p.C→MainMeasurements.Bounded p.D

def word (p:Grid) (i:Fin p.count):p.Tag:=fun g j=>(alphabet p.D).symm (finFunctionFinEquiv.symm i (finProdFinEquiv (g,j)))
def number (p:Grid) (v:p.Tag):Fin p.count:=finFunctionFinEquiv (fun z:Fin p.slots=>
  let t:=finProdFinEquiv.symm z;(alphabet p.D) (v t.1 t.2))
def order (p:Grid):Fin p.count≃p.Tag where
  toFun:=p.word
  invFun:=p.number
  left_inv i:=by
    apply finFunctionFinEquiv.symm.injective;funext j
    simp only [number,Equiv.symm_apply_apply,word,Equiv.apply_symm_apply,Prod.mk.eta];rfl
  right_inv v:=by
    funext g j
    let f:=fun z:Fin p.slots=>(alphabet p.D) (v (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2)
    change (alphabet p.D).symm (finFunctionFinEquiv.symm (finFunctionFinEquiv f) (finProdFinEquiv (g,j)))=_
    rw [finFunctionFinEquiv.symm_apply_apply f];simp only [f,Equiv.symm_apply_apply]

theorem bounds (p:Grid):p.count≤p.cap ∧ p.cap≤p.count^2:=by
  have simple:2^width p.D≤p.rad^2:=by
    have high:1<p.rad:=by dsimp only [rad];have h:=p.positive;omega
    have step:=Nat.pow_pred_clog_lt_self (by decide:1<2) high
    have pos:0<Nat.clog 2 p.rad:=Nat.clog_pos (by decide) high
    have eq_:Nat.clog 2 p.rad=Nat.clog 2 p.rad-1+1:=by omega
    change 2^Nat.clog 2 p.rad≤p.rad^2
    calc 2^Nat.clog 2 p.rad=2^(Nat.clog 2 p.rad-1)*2:=by conv_lhs=>rw [eq_,pow_succ]
         _≤p.rad*p.rad:=Nat.mul_le_mul step.le high
         _=p.rad^2:=(pow_two _).symm
  constructor
  · unfold count cap e;rw [pow_mul];exact Nat.pow_le_pow_left (big p.D) _
  · calc p.cap=(2^width p.D)^p.slots:=pow_mul ..
         _≤(p.rad^2)^p.slots:=Nat.pow_le_pow_left simple _
         _=p.count^2:=by simp only [count,←pow_mul];rw [Nat.mul_comm 2 p.slots]

theorem arg (i:Fin 3):N file (fun p=>p.dims i):=(tuple_field dims i).computes
theorem exponent:N file e:=mul (width_ file (fun p=>p.D) (arg 0)) (mul (arg 1) (arg 2))
theorem power {α:Type} (s:α→Word) (b n cap_:α→ℕ) (live:∀x,0<b x) (limit:∀x,b x^n x≤cap_ x)
    (base:N s b) (exp:N s n) (bound:N s cap_):N s (fun x=>b x^n x):=by
  let stop:=fun x=>cap_ x*b x
  have fits (x:α):b x^(n x+1)≤stop x:=by rw [pow_succ];exact Nat.mul_le_mul_right _ (limit x)
  have all:=PublicPower.from_ s b (fun x=>n x+1) stop live (fun _=>Nat.succ_pos _) fits base (plus exp (const s 1)) (mul bound base)
  apply (quot all base live).congr;intro x;dsimp only;rw [pow_succ,Nat.mul_div_cancel _ (live x)]

theorem rad_:N file rad:=plus (mul (const file 2) (arg 0)) (const file 1)
theorem slots_:N file slots:=mul (arg 1) (arg 2)
theorem count_:N padded count:=by
  have source:Computes padded file:=(copy padded).computes.second
  exact power padded rad slots cap (fun _=>Nat.succ_pos _) (fun x=>x.bounds.1) (source.then_ rad_) (source.then_ slots_) (copy padded).computes.first

structure Slice where
  p : Grid
  i : Fin p.count
  g : Fin p.G
namespace Slice
def raw (a:Slice):Word:=pair a.p.padded (pair (tally a.i.val) (tally a.g.val))
def out (a:Slice):Word:=encodeVector a.p.D a.p.C (a.p.word a.i a.g)
abbrev At:=Σa:Slice,Fin a.p.C
def src (z:At):Word:=pair z.1.raw (tally z.2.val)
theorem value:N src (fun z=>(digit z.1.p.D (z.1.p.word z.1.i z.1.g z.2)).val):=by
  let g:=fun z:At=>z.1.p
  have all:Computes src src:=(copy src).computes
  have source:Computes src (file∘g):=all.first.first.second
  have rank:N src (fun z=>z.1.i.val):=all.first.second.first
  have base:=source.then_ (rad_.reindex g)
  let pos:=fun z:At=>finProdFinEquiv (z.1.g,z.2)
  have index:N src (fun z=>(pos z).val):=plus all.second (mul (source.then_ ((arg 2).reindex g)) all.first.second.second)
  have fits (z:At):(g z).rad^(pos z).val≤(g z).cap:=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (pos z).isLt.le).trans (g z).bounds.1
  have part:=power src (rad∘g) (fun z=>(pos z).val) (cap∘g) (fun _=>Nat.succ_pos _) fits base index all.first.first.first
  apply (rem_ (quot rank part (fun _=>Nat.pow_pos (Nat.succ_pos _))) base (fun _=>Nat.succ_pos _)).congr
  intro z;change tally (finFunctionFinEquiv.symm z.1.i (pos z)).val=tally ((alphabet z.1.p.D) ((alphabet z.1.p.D).symm _)).val
  rw [Equiv.apply_symm_apply];rfl

theorem computed:Computes raw out:=by
  let b:=fun a:Slice=>decide (0<a.p.C)
  let p:=Slice.p
  have base:Computes raw (file∘p):=(copy raw).computes.first.second
  have n:N raw (fun a=>a.p.C):=base.then_ ((arg 2).reindex p)
  apply PermissionBridgeOrdinary.cases_file raw out b (lt_ (const raw 0) n)
  · apply (constant _ []).computes.congr;intro x
    have eq_:x.val.p.C=0:=Nat.eq_zero_of_not_pos (of_decide_eq_false x.property)
    symm;apply List.eq_nil_of_length_eq_zero;simp only [Function.comp_apply,out,encodeVector,Words.size,eq_,Nat.zero_mul]
  · let X:={a:Slice//b a=true};let back:X→Slice:=Subtype.val
    let to_:=fun z:Σa:X,Fin a.val.p.C=>(⟨z.1.val,z.2⟩:At)
    have width_file:=width_ raw (fun a=>a.p.D) (base.then_ ((arg 0).reindex p))
    have wr:N src (fun z=>width z.1.p.D):=(copy src).computes.first.then_ (width_file.reindex Sigma.fst)
    have item:=Words.nat_word src (fun z=>width z.1.p.D) (fun z=>(digit z.1.p.D (z.1.p.word z.1.i z.1.g z.2)).val)
      (fun z=>(digit z.1.p.D _).isLt.trans_le (big _)) wr value
    exact Words.write (raw∘back) (fun z=>width z.val.p.D) (fun z=>z.val.p.C) (fun z i=>((digit z.val.p.D (z.val.p.word z.val.i z.val.g i)).val:ℤ))
      (fun z=>of_decide_eq_true z.property) (n.reindex back) (item.reindex to_)
end Slice
end Grid
end Paper7.MainUniform.TupleWords
#print axioms Paper7.MainUniform.TupleWords.Grid.order
#print axioms Paper7.MainUniform.TupleWords.Grid.bounds
#print axioms Paper7.MainUniform.TupleWords.Grid.Slice.computed
