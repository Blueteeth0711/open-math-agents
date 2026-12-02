import OMAStatements.S_mo_351608

-- Credit: @Blueteeth0711

open OMA.S_mo_351608

theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at this
    have h2 := congrArg Complex.im this
    simp at h2; norm_num at h2
  · have := congrFun (congrFun h 0) 1
    simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two] at this
    norm_num at this
  · have := congrFun (congrFun h 0) 1
    simp [Y, Z, Matrix.mul_apply, Fin.sum_univ_two] at this
    have h2 := congrArg Complex.im this
    simp at h2; norm_num at h2
