import Paper7.NormalBarrierTimedBatch

/-! Ordinary time bounds without any polynomial workspace assumption.
All results include the actual complete output tape. The elementary
head-speed bound supplies a finite workspace only when a caller needs it. -/
noncomputable section
namespace Paper7.NormalBarrier
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsActive.Storage

theorem time_space {D:Decider} {o:Fin D.k} {x y:ReductionLanguages.Input} {t W:ℕ}
    (ret:FileCall.Returns D o x y t W):FileCall.Returns D o x y t t:=
  FileCall.from_clock D o x y t ⟨ret.1,ret.2.1,ret.2.2.1⟩

def Paid {α:Type} (src out:α→Word) (gas:α→ℕ):Prop:=
  ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀a,∃t≤gas a*(A*((src a).length+1)^e),
    FileCall.Returns D o (Fields.word (src a)) (Fields.word (out a)) t t

namespace Paid
attribute [local irreducible] Prints Computes
variable {α β:Type} {src req out ans:α→Word} {gas fuel:α→ℕ}

theorem of_timed (h:DensePacketRing.Timed src out gas):Paid src out gas:=by
  obtain ⟨D,o,A,e,go⟩:=h
  refine ⟨D,o,A,e,fun a=>?_⟩
  obtain ⟨t,small,ret⟩:=go a
  exact ⟨t,small,time_space ret⟩

theorem reindex (h:Paid src out gas) (f:β→α):Paid (src∘f) (out∘f) (gas∘f):=by
  obtain ⟨D,o,A,e,go⟩:=h
  exact ⟨D,o,A,e,fun a=>go (f a)⟩

theorem congr_ (h:Paid src out gas) (same:∀a,out a=ans a):Paid src ans gas:=by
  obtain ⟨D,o,A,e,go⟩:=h
  exact ⟨D,o,A,e,fun a=>same a ▸ go a⟩

theorem enlarge (h:Paid src out gas) (bound:∀a,gas a≤fuel a):Paid src out fuel:=by
  obtain ⟨D,o,A,e,go⟩:=h
  refine ⟨D,o,A,e,fun a=>?_⟩
  obtain ⟨t,small,ret⟩:=go a
  exact ⟨t,small.trans (Nat.mul_le_mul_right _ (bound a)),ret⟩

theorem pre (before:Prints src req) (h:Paid req out gas) (pos:∀a,0<gas a):Paid src out gas:=by
  obtain ⟨D,o,A,e,run_⟩:=h
  obtain ⟨M,k,B,b,begin_⟩:=forward before D o
  obtain ⟨H,l,size⟩:=before.size_bound
  let each:=fun n:ℕ=>A*(H*(n+1)^l+1)^e
  let call:=fun n:ℕ=>B*(n+1)^b
  have poly:PolyBound (fun n=>call n+1+each n):=by
    dsimp only [call,each]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,pay⟩:=poly
  refine ⟨M,k,C,d,fun a=>?_⟩
  let n:=(src a).length
  have lim:A*((req a).length+1)^e≤each n:=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (size a) 1) e)
  obtain ⟨t,ht,ret⟩:=run_ a
  obtain ⟨u,hu,done_⟩:=begin_ a _ t t ret
  have bound:=Nat.mul_le_mul_left (gas a) (pay n)
  have spent:=ht.trans (Nat.mul_le_mul_left (gas a) lim)
  have initial:=Nat.le_mul_of_pos_left (call n+1) (pos a)
  rw [Nat.mul_add] at bound
  refine ⟨u,?_,time_space done_⟩
  change u≤call n+1+t at hu
  change u≤gas a*(C*(n+1)^d)
  omega

theorem post (h:Paid src out gas) (finish:Prints (fun a=>pair (out a) (src a)) ans)
    (short:Small (fun a=>(src a).length) (fun a=>(out a).length))
    (pos:∀a,0<gas a):Paid src ans gas:=by
  obtain ⟨D,o,A,e,run_⟩:=h
  obtain ⟨M,k,B,b,go⟩:=callback (copy src) finish D o
  obtain ⟨H,l,size⟩:=short
  let call:=fun n:ℕ=>B*(n+H*(n+1)^l+1)^b
  let main:=fun n:ℕ=>A*(n+1)^e
  have poly:PolyBound (fun n=>call n+main n):=by
    dsimp only [call,main]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,pay⟩:=poly
  refine ⟨M,k,C,d,fun a=>?_⟩
  let n:=(src a).length
  have lim:B*((src a).length+(out a).length+1)^b≤call n:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left (size a) _) _) _)
  obtain ⟨t,ht,ret⟩:=run_ a
  obtain ⟨u,hu,done_⟩:=go a t t ret
  have bound:=Nat.mul_le_mul_left (gas a) (pay n)
  have initial:=Nat.le_mul_of_pos_left (call n) (pos a)
  rw [Nat.mul_add] at bound
  change t≤gas a*main n at ht
  refine ⟨u,?_,time_space done_⟩
  change u≤B*((src a).length+(out a).length+1)^b+t at hu
  change u≤gas a*(C*(n+1)^d)
  omega

theorem sequence (first:Paid src req gas) (second:Paid req out gas)
    (short:Small (fun a=>(src a).length) (fun a=>(req a).length))
    (pos:∀a,0<gas a):Paid src out gas:=by
  obtain ⟨H,h,size⟩:=short
  obtain ⟨D,o,A,e,go⟩:=first
  obtain ⟨V,r,B,b,last⟩:=second
  let P:=fun n:ℕ=>A*(n+1)^e
  let Q:=fun n:ℕ=>B*(H*(n+1)^h+1)^b
  have poly:PolyBound (fun n=>P n+1+Q n):=by
    dsimp only [P,Q]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=poly
  refine ⟨call D o V,Preparation.slot o r,C,c,fun a=>?_⟩
  obtain ⟨t,ht,left⟩:=go a
  obtain ⟨u,hu,right⟩:=last a
  obtain ⟨n,clock,ret⟩:=FileCall.executed D o V r _ _ _ t u t u left right
  have small:B*((req a).length+1)^b≤Q (src a).length:=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (size a) 1) b)
  have time_:u≤gas a*Q (src a).length:=hu.trans (Nat.mul_le_mul_left _ small)
  have bounds:=Nat.mul_le_mul_left (gas a) (pay (src a).length)
  have pp:=pos a
  refine ⟨n,?_,time_space ret⟩
  change t≤gas a*P (src a).length at ht
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at bounds
  omega

end Paid
end Paper7.NormalBarrier
#print axioms Paper7.NormalBarrier.Paid.sequence
