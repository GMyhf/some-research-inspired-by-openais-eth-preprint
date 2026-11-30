import Paper7.WordMultiTapeOpcodePasses

/-! On its actual public record tape the fixed printer emits exactly the
instruction bytes of the physical interpreter. Its exact number of
ordinary steps and the final positions of both heads are established. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.Printer
open Guarded

theorem record_run (f : ℤ→Sym) (x : Fetch) (p : ℤ) (ys : List Cmd) (loaded : Loaded f p (record x)) :
    Executes f ⟨.start,p,ys⟩ (ticks x) ⟨.start,p+(record x).length,ys++instructions x⟩ := by
  let n:=x.addr
  let right:=List.replicate n (Cmd.plain .right)
  let left:=List.replicate n (Cmd.plain .left)
  let head:=ys++right
  let mid:=head++[x.instr]
  let final_:=mid++left
  obtain ⟨start,data,term⟩:=record_parts f p x loaded
  have A : Executes f ⟨.start,p,ys⟩ 1 ⟨.forward,p+1,ys⟩ := by
    simpa [go,action,displacement] using first f ⟨.start,p,ys⟩ _ start
  have B : Executes f ⟨.forward,p+1,ys⟩ n ⟨.forward,p+1+n,head⟩ := by
    have all (i : Fin n) : f (p+1+(i.val:ℤ)*displacement 2)=.tick := by simpa [displacement] using data i
    simpa [displacement,some_repeat,head,right] using ticks_pass f .forward 2 (some (.plain .right)) rfl n (p+1) ys all
  have C : Executes f ⟨.forward,p+1+n,head⟩ 1 ⟨.backward,p+n,mid⟩ := by
    have e : p+1+n+(-1)=p+n := by omega
    simpa [go,action,displacement,e,mid] using first f ⟨.forward,p+1+n,head⟩ _ term
  have D : Executes f ⟨.backward,p+n,mid⟩ n ⟨.backward,p,final_⟩ := by
    have all (i : Fin n) : f (p+n+(i.val:ℤ)*displacement 0)=.tick := by
      let j : Fin n:=⟨n-1-i.val,by omega⟩
      have eq : p+n+(i.val:ℤ)*displacement 0=p+1+j.val := by dsimp [displacement,j];omega
      rw [eq];exact data j
    simpa [displacement,some_repeat,final_,left] using ticks_pass f .backward 0 (some (.plain .left)) rfl n (p+n) mid all
  have E : Executes f ⟨.backward,p,final_⟩ 1 ⟨.skip,p+1,final_⟩ := by
    simpa [go,action,displacement] using first f ⟨.backward,p,final_⟩ _ start
  have F : Executes f ⟨.skip,p+1,final_⟩ n ⟨.skip,p+1+n,final_⟩ := by
    have all (i : Fin n) : f (p+1+(i.val:ℤ)*displacement 2)=.tick := by simpa [displacement] using data i
    simpa [displacement,none_repeat] using ticks_pass f .skip 2 none rfl n (p+1) final_ all
  have G : Executes f ⟨.skip,p+1+n,final_⟩ 1 ⟨.start,p+1+n+1,final_⟩ := by
    simpa [go,action,displacement] using first f ⟨.skip,p+1+n,final_⟩ _ term
  have all:=((((((A.then B).then C).then D).then E).then F).then G)
  have time : 1+n+1+n+1+n+1=ticks x:=by dsimp [n,ticks];omega
  have pos : p+1+n+1=p+(record x).length:=by rw [record_len];dsimp [n];omega
  have out : final_=ys++instructions x:=by simp [final_,mid,head,right,left,instructions,visit,n,List.append_assoc]
  simpa only [time,pos,out] using all

theorem records_run (f : ℤ→Sym) (xs : List Fetch) (p : ℤ) (ys : List Cmd) (loaded : Loaded f p (file xs)) :
    Executes f ⟨.start,p,ys⟩ (xs.map ticks).sum ⟨.start,p+(file xs).length,ys++xs.flatMap instructions⟩ := by
  induction xs generalizing p ys with
  | nil=>simp [file,Executes,MultiTape.run]
  | cons x xs ih=>
    obtain ⟨a,b⟩:=loaded_parts f p (record x) (file xs) loaded
    have first_:=record_run f x p ys a
    have all:=first_.then (ih (p+(record x).length) (ys++instructions x) b)
    simpa only [List.map_cons,List.sum_cons,file,List.flatMap_cons,List.length_append,Nat.cast_add,List.append_assoc,add_assoc] using all

def sourceTape (xs : List Sym) (i : ℤ) : Sym :=
  if i<0 then .begin else xs[i.toNat]?.getD .begin

theorem source_loaded (xs : List Sym) : Loaded (sourceTape xs) 0 xs := by intro i;simp [sourceTape]

theorem generate (xs : List Fetch) :
    let src:=file xs
    let op:=xs.flatMap instructions
    let steps:=(xs.map ticks).sum
    let C:=MultiTape.run machine (config (sourceTape src) ⟨.start,0,[]⟩) steps
    C.head 0=src.length ∧ C.head 1=op.length ∧
      (∀i j,C.tape 1 i j=symbol (.call (tape op i)) j) ∧ steps≤3*src.length := by
  have h:=records_run (sourceTape (file xs)) xs 0 [] (source_loaded _)
  change MultiTape.run _ _ _=_ at h
  dsimp only
  rw [h]
  simpa [config] using (size_cost xs).1

end Paper7.WordSimulation.MultiTape.RecordSource.Printer
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.Printer.record_run
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.Printer.generate
