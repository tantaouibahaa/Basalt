-- Different string literals are different strings.
-- expect-error: type mismatch

theorem bad : "abc" = "abd" := rfl
