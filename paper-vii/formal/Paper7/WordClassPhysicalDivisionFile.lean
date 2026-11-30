import Paper7.WordClassPhysicalDivision

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation WordSimulation.Division
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

theorem valid_file {α:Type} {s:α→W} {w:α→ℕ} {x y:(a:α)→WordSimulation.Word (w a)}
    (size_:Num s w) (X:Prints s (fun a=>List.ofFn (x a))) (Y:Prints s (fun a=>List.ofFn (y a))) :
    Flag s (fun a=>valid (x a) (y a)) := by
  let S:=indexed s w
  have head:Prints S (s∘Sigma.fst):=(copy S).first
  have ix:Num S (fun p=>p.2.val):=(copy S).second
  have first_:=first_file (head.then_ (Y.reindex Sigma.fst)) Sigma.snd ix
  have clear_:=clear_file (head.then_ (X.reindex Sigma.fst)) Sigma.snd ix
  apply (any (f:=fun a v=>first (y a) v && clear (x a) v) size_ (lut (· && ·) first_ clear_)).congr
  intro a;simp [valid]

theorem surviving_file {α:Type} {s:α→W} {w:α→ℕ} {x y:(a:α)→WordSimulation.Word (w a)}
    (size_:Num s w) (X:Prints s (fun a=>List.ofFn (x a))) (Y:Prints s (fun a=>List.ofFn (y a)))
    (j:(a:α)→Fin (w a)) (port:Num s (fun a=>(j a).val)) :
    Flag s (fun a=>surviving (x a) (y a) (j a)) := by
  let S:=indexed s w
  have head:Prints S (s∘Sigma.fst):=(copy S).first
  have ix:Num S (fun p=>p.2.val):=(copy S).second
  have sz:=head.then_ (size_.reindex Sigma.fst)
  have right:=head.then_ (Y.reindex Sigma.fst)
  have target:=head.then_ (port.reindex Sigma.fst)
  have q:=quotient_file (asBits (head.then_ (X.reindex Sigma.fst))) (asBits right) sz ix
  have rb:=word_bit q target
  have first_:=first_file right Sigma.snd ix
  have offset:=MainUniform.Numbers.plus ix.computes target.computes
  have fits:=Capped.totalize (MainUniform.Numbers.lt_ offset sz.computes)
  let f (a:α) (v:Fin (w a)):=first (y a) v && (decide (v.val+(j a).val<w a) &&
    (quotientValue (bitWord (x a)) (bitWord (y a)) v.val).getLsbD (j a))
  have step:Flag S (fun p=>f p.1 p.2):=lut (· && ·) first_ (lut (· && ·) fits rb)
  apply (any (f:=f) size_ step).congr
  intro a;simp [surviving,f]

theorem div_ports (x y:WordSimulation.Word w) :
    [valid x y]++(List.ofFn (first y)++List.ofFn (surviving x y))=
      List.ofFn (fun i=>Extra.divisionValue x y (divisionPort w i)) := by
  rw [←divided_value]
  rw [List.ofFn_add,List.ofFn_add]
  rw [←List.append_assoc]
  apply congrArg₂ List.append
  · apply congrArg₂ List.append
    · rw [List.ofFn_succ]
      rfl
    · apply congrArg List.ofFn
      funext j
      have eq : Fin.castLE (Nat.le_add_right (1+w) w) (Fin.natAdd 1 j) =
          ⟨j.val+1,by have hj:=j.isLt;omega⟩:=Fin.ext (by simp;omega)
      rw [eq,(divisions w).2.1];rfl
  · apply congrArg List.ofFn
    funext j
    have eq:Fin.natAdd (1+w) j=⟨w+j.val+1,by have hj:=j.isLt;omega⟩:=Fin.ext (by simp;omega)
    rw [eq,(divisions w).2.2];rfl

theorem division_file {α:Type} {s:α→W} {w:α→ℕ} {x y:(a:α)→WordSimulation.Word (w a)}
    (size_:Num s w) (X:Prints s (fun a=>List.ofFn (x a))) (Y:Prints s (fun a=>List.ofFn (y a))) :
    Prints s (fun a=>List.ofFn (fun i=>Extra.divisionValue (x a) (y a) (divisionPort (w a) i))) := by
  let S:=indexed s w
  have head:Prints S (s∘Sigma.fst):=(copy S).first
  have ix:Num S (fun p=>p.2.val):=(copy S).second
  have y_:=head.then_ (Y.reindex Sigma.fst)
  have first_:=first_file y_ Sigma.snd ix
  have bits_:=surviving_file (head.then_ (size_.reindex Sigma.fst)) (head.then_ (X.reindex Sigma.fst)) y_ Sigma.snd ix
  exact ((valid_file size_ X Y).append ((vector s w (fun a j=>first (y a) j) size_ first_).append
    (vector s w (fun a j=>surviving (x a) (y a) j) size_ bits_))).congr (fun a=>div_ports (x a) (y a))

end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.division_file
