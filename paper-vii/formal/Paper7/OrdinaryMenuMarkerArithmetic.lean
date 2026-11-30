import Paper7.OrdinaryMenuMarkerNames
import Paper7.OrdinaryMenuDigitFiles
import Paper7.NativeValueChoiceBudgets

/-! Dot products, the common column name and the sign of a paired
marker use the actual bits of the slot and packet words. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.MarkerFiles
open MarkerBatch MarkerHost NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes
def bitFin(x:Bit):Fin 2:=(ZMod.finEquiv 2).symm x
def num(v:Vec a):ℕ:=(finFunctionFinEquiv (fun i=>bitFin (v i))).val
theorem val_(v:Bit):(bitFin v).val=v.val:=by rfl
theorem zvec(x:Fin (2^a)):num (encode x)=x.val:=by
  unfold num
  apply congrArg Fin.val
  apply finFunctionFinEquiv.symm.injective
  rw [Equiv.symm_apply_apply];funext i;apply Fin.ext
  change (if x.val.testBit i.val then (1:Bit) else 0).val=(x.val/2^i.val)%2
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h: (x.val/2^i.val)%2<2:=Nat.mod_lt _ (by decide)
  by_cases e:(x.val/2^i.val)%2=1
  · rw [e];decide
  · have zero:(x.val/2^i.val)%2=0:=by omega
    rw [zero];decide
theorem dot_nat(x y:Vec a):(dot x y).val=(∑i,(x i).val*(y i).val)%2:=by
  let n:=∑i,(x i).val*(y i).val
  have eq_:(n:Bit)=dot x y:=by simp [n,dot]
  rw [←eq_,ZMod.val_natCast]

variable {X:Type}{s:X→Files.Word}{a:X→ℕ}
variable (count_:Num s a)(cap:Num s (fun p=>2^a p))
def name (x:(p:X)→Vec (a p)):=fun p=>num (x p)
include cap in
theorem component (x:(p:X)→Vec (a p))(raw:Num s (name x)):
    Num (indexed s a) (fun q:At a=>(x q.1 q.2).val):=
  DigitFiles.coordinate (s:=indexed s a) 1 (fun (q:At a) i=>bitFin (x q.1 i)) Sigma.snd
    ((copy (indexed s a)).first.then_ (raw.reindex Sigma.fst)) (copy (indexed s a)).second
    ((copy (indexed s a)).first.then_ (cap.reindex Sigma.fst))
include count_ cap in
theorem dot_bits (x y:(p:X)→Vec (a p))(left:Num s (name x))(right:Num s (name y)):
    Num s (fun p=>(dot (x p) (y p)).val):=by
  let l:=component cap x left;let r:=component cap y right
  have all_:=ChoiceGrid.sum_file (fun p i=>(x p i).val*(y p i).val) count_ (Capped.totalize (mul l.computes r.computes))
  exact (Capped.totalize (rem_ all_.computes (const s 2) (fun _=>by decide))).congr (fun p=>congrArg tally (dot_nat (x p) (y p)).symm)
include count_ cap in
theorem add_vec(x y:(p:X)→Vec (a p))(left:Num s (name x))(right:Num s (name y)):
    Num s (fun p=>num (x p+y p)):=by
  let S:=indexed s a;let l:=component cap x left;let r:=component cap y right
  have sum:=Capped.totalize (rem_ (plus l.computes r.computes) (const S 2) (fun _=>by decide))
  exact DigitFiles.encoded 1 (fun p i=>bitFin ((x p+y p) i)) count_ cap
    (sum.congr (fun q=>congrArg tally (ZMod.val_add (x q.1 q.2) (y q.1 q.2)).symm))

structure Input where
  a:ℕ
  x:Fin (2^a)
  b:Vec a
  g:Pkt a
namespace Input
def dim(p:Input):=pair (tally p.a) (tally (2^p.a))
def file(p:Input):=pair p.dim (pair (tally p.x.val) (pair (tally (num p.b)) (pair (tally p.g.1.val) (tally (num p.g.2)))))
theorem word :Num file (fun p=>num (encode p.x)):=((copy file).second.first).congr (fun p=>congrArg tally (zvec p.x).symm)
theorem endBit:Flag file (fun p=>decide (ell (encode p.x) p.b p.g=0)):=by
  let z:=copy file;let a:=z.first.first;let n:=z.first.second
  let b:=z.second.second.first;let g:=z.second.second.second
  have d:=dot_bits a n Input.b (fun p=>encode p.x) b word
  have w:=dot_bits a n Input.b (fun p=>p.g.2) b g.second
  let raw:=plus (mul (plus (const file 1) d.computes) g.first.computes) w.computes
  let v:=Capped.totalize (rem_ raw (const file 2) (fun _=>by decide))
  apply (Capped.totalize (equals v.computes (const file 0))).congr
  intro p;apply congrArg (fun x:Bool=>[x]);apply decide_eq_decide.mpr
  let d:=dot p.b (encode p.x);let g:=p.g.1;let w:=dot p.b p.g.2
  have eq_:(((1+d.val)*g.val+w.val:ℕ):Bit)=ell (encode p.x) p.b p.g:=by simp [ell,d,g,w]
  have zero:(ell (encode p.x) p.b p.g).val=0 ↔ ell (encode p.x) p.b p.g=0:=ZMod.val_eq_zero _
  rw [←ZMod.val_natCast,eq_];exact zero
theorem shared:Num file (fun p=>num (MarkerNames.origin (encode p.x) p.g).2):=by
  let z:=copy file;let g:=z.second.second.second
  have plus_:=add_vec z.first.first z.first.second (fun p:Input=>p.g.2) (fun p=>encode p.x) g.second word
  apply (NativeDfsLeaf.MaskFile.choose (Capped.totalize (equals g.first.computes (const file 0))) g.second plus_).congr
  intro p;by_cases zero:p.g.1=0
  · simp [MarkerNames.origin,zero]
  · have nz:p.g.1.val≠0:=fun v=>zero ((ZMod.val_eq_zero _).mp v)
    simp [MarkerNames.origin,nz,zero,u]
end Input
end Paper7.OrdinaryMenuPublic.MarkerFiles
#print axioms Paper7.OrdinaryMenuPublic.MarkerFiles.Input.endBit
#print axioms Paper7.OrdinaryMenuPublic.MarkerFiles.Input.shared
