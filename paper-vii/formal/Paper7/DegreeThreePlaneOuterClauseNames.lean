import Paper7.DegreeThreePlaneOuterClauseData
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.Figure
private def bendOwner:Fin 46→ℕ:=(fun v=>(if v.val<23 then 0 else (if v.val<34 then 0 else (if v.val<40 then (if v.val<37 then 0 else (if v.val<38 then 0 else 3)) else (if v.val<43 then (if v.val<41 then 16 else (if v.val<42 then 17 else 25)) else (if v.val<44 then 26 else (if v.val<45 then 34 else 35)))))))
private def bendIndex:Fin 46→ℕ:=(fun v=>(if v.val<23 then 0 else (if v.val<34 then 0 else (if v.val<40 then (if v.val<37 then 0 else (if v.val<38 then 0 else (if v.val<39 then 0 else 1))) else 0))))
private def lineOwner:Fin 51→ℕ:=(fun v=>(if v.val<25 then (if v.val<12 then (if v.val<6 then (if v.val<3 then (if v.val<1 then 0 else (if v.val<2 then 1 else 2)) else 3) else (if v.val<9 then (if v.val<7 then 4 else (if v.val<8 then 5 else 6)) else (if v.val<10 then 7 else (if v.val<11 then 8 else 9)))) else (if v.val<18 then (if v.val<15 then (if v.val<13 then 10 else (if v.val<14 then 11 else 12)) else (if v.val<16 then 13 else (if v.val<17 then 14 else 15))) else (if v.val<21 then (if v.val<19 then 16 else (if v.val<20 then 16 else 17)) else (if v.val<23 then (if v.val<22 then 17 else 18) else (if v.val<24 then 19 else 20))))) else (if v.val<38 then (if v.val<31 then (if v.val<28 then (if v.val<26 then 21 else (if v.val<27 then 22 else 23)) else (if v.val<29 then 24 else 25)) else (if v.val<34 then (if v.val<32 then 26 else (if v.val<33 then 26 else 27)) else (if v.val<36 then (if v.val<35 then 28 else 29) else (if v.val<37 then 30 else 31)))) else (if v.val<44 then (if v.val<41 then (if v.val<39 then 32 else (if v.val<40 then 33 else 34)) else (if v.val<42 then 34 else 35)) else (if v.val<47 then (if v.val<45 then 36 else (if v.val<46 then 37 else 38)) else (if v.val<49 then (if v.val<48 then 39 else 40) else (if v.val<50 then 41 else 42)))))))
private def lineIndex:Fin 51→ℕ:=(fun v=>(if v.val<25 then (if v.val<12 then (if v.val<6 then (if v.val<3 then 0 else (if v.val<4 then 0 else (if v.val<5 then 1 else 2))) else 0) else (if v.val<18 then 0 else (if v.val<21 then (if v.val<19 then 0 else (if v.val<20 then 1 else 0)) else (if v.val<23 then (if v.val<22 then 1 else 0) else 0)))) else (if v.val<38 then (if v.val<31 then (if v.val<28 then 0 else (if v.val<29 then 0 else (if v.val<30 then 0 else 1))) else (if v.val<34 then (if v.val<32 then 0 else (if v.val<33 then 1 else 0)) else 0)) else (if v.val<44 then (if v.val<41 then 0 else (if v.val<42 then 1 else (if v.val<43 then 0 else 1))) else 0))))
private theorem bs:∀(e:E)(i:Fin (bends e)),38≤(node (.inr ⟨e,i⟩)).val ∧ bendOwner (node (.inr ⟨e,i⟩))=e.val ∧ bendIndex (node (.inr ⟨e,i⟩))=i.val:=by decide
private theorem ls:∀(e:E)(i:Fin (bends e+1)),lineOwner (segment ⟨e,i⟩)=e.val ∧ lineIndex (segment ⟨e,i⟩)=i.val:=by decide

theorem nodes_injective:Function.Injective node:=by
  rintro (v|⟨e,i⟩) (w|⟨f,j⟩) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (Fin.val : Fin 46→ℕ) h))
  · have g:=congrArg Fin.val h;change v.val=(node (.inr ⟨f,j⟩)).val at g;have lo:=(bs f j).1;have hi:=v.isLt;change v.val<38 at hi;omega
  · have g:=congrArg Fin.val h;change (node (.inr ⟨e,i⟩)).val=w.val at g;have lo:=(bs e i).1;have hi:=w.isLt;change w.val<38 at hi;omega
  · have a:=congrArg bendOwner h;have b:=congrArg bendIndex h
    rw [(bs e i).2.1,(bs f j).2.1] at a;rw [(bs e i).2.2,(bs f j).2.2] at b
    have ef:e=f:=Fin.ext a;subst f;exact congrArg Sum.inr (congrArg (Sigma.mk e) (Fin.ext b))

theorem segments_injective:Function.Injective segment:=by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  have a:=congrArg lineOwner h;have b:=congrArg lineIndex h
  rw [(ls e i).1,(ls f j).1] at a;rw [(ls e i).2,(ls f j).2] at b
  have ef:e=f:=Fin.ext a;subst f;exact congrArg (Sigma.mk e) (Fin.ext b)
private theorem all_ends:∀(e:E)(i:Fin (bends e+1)),segments.src (segment ⟨e,i⟩)=node (start graph bends ⟨e,i⟩) ∧ segments.dst (segment ⟨e,i⟩)=node (stop graph bends ⟨e,i⟩):=by decide
theorem ends (i:Arc bends):segments.src (segment i)=node (start graph bends i) ∧ segments.dst (segment i)=node (stop graph bends i):=all_ends i.1 i.2
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.Figure
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.Figure.segments_injective
