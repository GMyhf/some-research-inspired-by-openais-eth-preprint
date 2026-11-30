import Paper7.NativeDfsOriginRowProgram
import Paper7.AlgebraPermissionCoordinateInput
import Paper7.AlgebraPermissionExposedSliceFile

/-! The streaming parent takes the signed row exactly as it was
printed, followed by the nominal child vector and its current
accumulator. It returns the complete next accumulator file. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.RowFile
open NativeBinary FinitePrecision PermissionCoordinateInput WordRows NativeRationalLocalProgram
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def params (B p n C ln ld:ℕ):Fin 6→ℕ:=![B,p,n,C,ln,ld]
abbrev bT:Term 6:=.var 0
abbrev pT:Term 6:=.var 1
abbrev nT:Term 6:=.var 2
abbrev cT:Term 6:=.var 3
abbrev lnT:Term 6:=.var 4
abbrev ldT:Term 6:=.var 5
def next_ (x:Term h):Term h:=x.plus (.constant 1)
def wT:Term 6:=bT.plus pT
def denT:Term 6:=next_ lnT
def srcT:Term 6:=denT.plus (next_ ldT)
def dstT:Term 6:=cell srcT nT cT
def capT:Term 6:=cell dstT wT cT
def device:Family 6:=WordRows.program bT wT nT cT (.constant 0) lnT denT ldT srcT dstT capT

def payload (B p n C ln ld:ℕ) (A D:ℤ) (x:ℕ→Word n) (y:ℕ→Word (B+p)):List Bool:=
  encode (ln+1) (A:Word (ln+1))++(encode (ld+1) (D:Word (ld+1))++(words n C x++words (B+p) C y))

theorem gather (w C a:ℕ) (m:ℤ→Bool) (x:ℕ→Word w) (h:∀i<C,view m (component a w i) w=encode _ (x i)):
    view m a (w*C)=words w C x:=by
  induction C with
  | zero=>rfl
  | succ C ih=>
    have old:=ih (fun i hi=>h i (by omega))
    have last_:view m (a+w*C) w=encode w (x C):=h C (Nat.lt_succ_self C)
    rw [Nat.mul_succ,view_append,old,last_]
    simp only [words,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem computed (B p n C ln ld:ℕ) (A D:ℤ) (x:ℕ→Word n) (y:ℕ→Word (B+p))
    (pos:0<p) (width:n≤B+p) (nz:D≠0) (height:D.natAbs≤2^B) (as_:A.natAbs<2^ln) (ds_:D.natAbs<2^ld):
    let v:=params B p n C ln ld;let m:=memory (payload B p n C ln ld A D x y)
    view (rows 0 m (device.rows v)) (dstT.eval v) ((wT.times cT).eval v)=
      words (B+p) C (fun i=>multiplier B p A D*((x i).val:Word (B+p))+y i):=by
  let v:=params B p n C ln ld;let W:=B+p;let X:=ln+1+(ld+1);let Y:=component X n C;let Z:=component Y W C
  let num:=encode (ln+1) (A:Word (ln+1));let den:=encode (ld+1) (D:Word (ld+1))
  let xs:=words n C x;let ys:=words W C y
  let m:=memory (num++(den++(xs++ys)))
  have wires:denT.eval v=ln+1 ∧ srcT.eval v=X ∧ dstT.eval v=Y ∧ capT.eval v=Z:=by
    refine ⟨rfl,rfl,?_,?_⟩
    · rw [dstT,cell_value];rfl
    · rw [capT,cell_value,dstT,cell_value];rfl
  obtain ⟨nraw,left_⟩:=view_split m 0 num _ (memory_view _)
  obtain ⟨draw,rest⟩:=view_split m _ den _ left_
  obtain ⟨xb,yb⟩:=view_split m _ xs ys rest
  have sizes:num.length=ln+1 ∧ den.length=ld+1 ∧ xs.length=n*C:=⟨encode_length ..,encode_length ..,(bytes ..).trans (Nat.mul_comm ..)⟩
  simp only [sizes.1,sizes.2.1,sizes.2.2,Nat.zero_add] at nraw draw xb yb
  have uw:wT.eval v=W:=rfl
  have xr (i:ℕ) (hi:i<C):view m (component X n i) n=encode _ (x i):=by
    exact field n C X i x m hi (by rwa [show (words n C x).length=n*C from sizes.2.2])
  have yr (i:ℕ) (hi:i<C):view m (component Y W i) W=encode _ (y i):=field W C Y i y m hi yb
  have run_:=row_value bT wT nT cT (.constant 0) lnT denT ldT srcT dstT capT v m A D x y nz height
    (by change B<B+p;omega) as_ ds_ (by change 0+(ln+1)≤capT.eval v;rw [wires.2.2.2];dsimp [Z,Y,X,component];omega)
    (by rw [wires.1,wires.2.2.2];change X≤Z;dsimp [Z,Y,component];omega) width
    (by rw [wires.2.1,wires.2.2.1];rfl) (by rw [wires.2.2.1,wires.2.2.2];rfl) nraw (wires.1 ▸ draw)
    (wires.2.1 ▸ xr) (wires.2.2.1 ▸ yr)
  dsimp only;rw [Term.times_value,wires.2.2.1,uw]
  exact gather W C Y _ _ (wires.2.2.1 ▸ run_.2)

theorem ordinary:∃M:Decider,∃o:Fin M.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin M o f (fun l=>K*(l+1)^e) ∧
    ∀B p n C ln ld,∀A D:ℤ,∀(x:ℕ→Word n) (y:ℕ→Word (B+p)),0<p→n≤B+p→D≠0→D.natAbs≤2^B→A.natAbs<2^ln→D.natAbs<2^ld→
    Fields.bits (f (RawFamily.binarySource (by decide:6≤252) (params B p n C ln ld) (payload B p n C ln ld A D x y)))=
      words (B+p) C (fun i=>multiplier B p A D*((x i).val:Word (B+p))+y i):=by
  obtain ⟨M,o,f,K,e,fee,run_⟩:=PermissionExposedSliceFile.ordinary device (by decide:6≤252) dstT (wT.times cT)
  refine ⟨M,o,f,K,e,fee,?_⟩;intro B p n C ln ld A D x y pos width nz height as_ ds_
  exact (run_ ..).trans (computed B p n C ln ld A D x y pos width nz height as_ ds_)
end Paper7.NativeDfsOrigin.RowFile
#print axioms Paper7.NativeDfsOrigin.RowFile.ordinary
