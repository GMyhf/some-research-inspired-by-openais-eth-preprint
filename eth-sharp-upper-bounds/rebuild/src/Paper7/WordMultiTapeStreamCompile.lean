import Paper7.WordMultiTapeStreamOpcodes

/-! Single-pass finite-control compilation of all public address records,
including the terminal symbol and the exact clock of the physical pass. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.StreamCode
open Guarded

def price (x : Fetch) := 2*x.addr+3

theorem record_run (f : ℤ→Sym) (x : Fetch) (p : ℤ) (ls : List Cmd) (h : Printer.Loaded f p (record x)) :
    Runs f (state .head p 0 ls) (price x) (state .head (p+(record x).length) 0 (ls++instructions x)) := by
  obtain ⟨start,data,term⟩:=Printer.record_parts f p x h
  let n:=x.addr
  let rs:=ls++List.replicate n (.plain .right : Cmd)
  let op:=rs++[x.instr]
  let out:=op++List.replicate n (.plain .left : Cmd)
  let q:=p+1+n+1
  have a : command .head (f p) (origin 0)=⟨.forward,2,1,none⟩:=by rw [start];rfl
  have A : Runs f (state .head p 0 ls) 1 (state .forward (p+1) 0 ls):=by simpa [displacement] using one f _ _ _ _ _ a
  have B : Runs f (state .forward (p+1) 0 ls) n (state .forward (p+1+n) n rs):=by simpa [rs] using forward f (p+1) 0 n ls data
  have c : command .forward (f (p+1+n)) (origin n)=⟨.back,2,1,some x.instr⟩:=by rw [term];rfl
  have C : Runs f (state .forward (p+1+n) n rs) 1 (state .back q n op):=by simpa [displacement,q,op] using one f _ _ _ _ _ c
  have D:=backward f q n op
  have e : command .back (f q) (origin 0)=⟨.head,1,1,none⟩:=by simp [origin,command]
  have E : Runs f (state .back q 0 out) 1 (state .head q 0 out):=by simpa [displacement] using one f _ _ _ _ _ e
  have path:=((((A.chain driver B).chain driver C).chain driver D).chain driver E)
  have time : 1+n+1+n+1=price x:=by dsimp [price,n];omega
  have pos : q=p+(record x).length:=by rw [record_len];dsimp [q,n];omega
  have output : out=ls++instructions x:=by simp [out,op,rs,instructions,visit,n,List.append_assoc]
  simpa only [time,pos,output] using path

theorem all (f : ℤ→Sym) (xs : List Fetch) (p : ℤ) (ls : List Cmd) (h : Printer.Loaded f p (file xs)) :
    Runs f (state .head p 0 ls) (xs.map price).sum (state .head (p+(file xs).length) 0 (ls++xs.flatMap instructions)) := by
  induction xs generalizing p ls with
  | nil=>simp [file,Runs,Cursors.Runs,run]
  | cons x xs ih=>
    obtain ⟨left,right⟩:=Printer.loaded_parts f p (record x) (file xs) h
    have path:=(record_run f x p ls left).chain driver (ih (p+(record x).length) (ls++instructions x) right)
    simpa only [List.map_cons,List.sum_cons,file,List.flatMap_cons,List.length_append,Nat.cast_add,List.append_assoc,add_assoc] using path

def stop : Mode→Bool | .done=>true | _=>false
def machine := Cursors.haltMachine driver (fun m _=>stop m)
def frame (f : ℤ→Sym) (s : Cursors.State Mode Cmd 2) := Cursors.frame driver (inputs f) s

theorem still (m : Mode) (v : Fin 2→Sym) (h : stop m=true) : driver.transition m v=⟨m,fun _=>1,none⟩ := by
  cases m <;> try contradiction
  apply Cursors.Rule.mk.injEq .. |>.mpr
  exact ⟨rfl,funext (fun i=>by fin_cases i <;> rfl),rfl⟩

theorem complete (f : ℤ→Sym) (xs : List Fetch) (h : Printer.Loaded f 0 (file xs)) (eof : f (file xs).length=empty) :
    let ops:=xs.flatMap instructions++[.plain .halt]
    let R:=frame f (state .done (file xs).length 0 ops)
    run machine (frame f (state .head 0 0 [])) ((xs.map price).sum+1)=R ∧
      machine.table[code (read R)]=none := by
  dsimp only
  have first:=all f xs 0 [] h
  simp only [Int.zero_add,List.nil_append] at first
  have eq : command .head (f (file xs).length) (origin 0)=⟨.done,1,1,some (.plain .halt)⟩:=by rw [eof];rfl
  have last : Runs f (state .head (file xs).length 0 (xs.flatMap instructions)) 1
      (state .done (file xs).length 0 (xs.flatMap instructions++[.plain .halt])):=by simpa [displacement] using one f _ _ _ _ _ eq
  refine ⟨?_,Cursors.inactive driver _ _ _ rfl⟩
  unfold machine frame
  rw [Cursors.halt_run driver stop still]
  exact first.chain driver last

theorem price_bound (xs : List Fetch) : (xs.map price).sum≤2*(file xs).length := by
  induction xs with
  | nil=>simp [file]
  | cons x xs ih=>
    change (xs.map price).sum≤2*(xs.flatMap record).length at ih
    simp only [List.map_cons,List.sum_cons,file,List.flatMap_cons,List.length_append,record_len,price]
    omega

end Paper7.WordSimulation.MultiTape.RecordSource.StreamCode
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.StreamCode.complete
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.StreamCode.price_bound
